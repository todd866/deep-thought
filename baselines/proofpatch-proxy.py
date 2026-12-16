#!/usr/bin/env python3
"""Independent reconstruction of the published vacuity probe, NOT ProofPatch.
Run with a local Lean project containing a built .lake/packages/mathlib.
Absence of a proof is unknown. Never install, build or change any dependencies.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
NAMED = ["simp", "omega", "nlinarith", "aesop", "decide"]
# These are explicitly exploratory, never counted in the named-tactics score.
EXTRA = ["grind", "linarith", "simp_all", "contradiction"]
BUDGET = 200000
HEADER = f"""import Mathlib.Tactic.Linarith
import Aesop
import Lean
set_option maxHeartbeats {BUDGET}
set_option autoImplicit false
open Lean Meta Elab Term in
elab "ppFalse% " t:ident : term => do
  let info ← getConstInfo t.getId
  unless info.isTheorem do throwError "expected a theorem"
  forallTelescope info.type fun xs _ => mkForallFVars xs (mkConst ``False)
"""


def setup(packages):
    paths = sorted(packages.glob("*/.lake/build/lib/lean"))
    if not (packages / "mathlib/.lake/build/lib/lean/Mathlib/Tactic/Linarith.olean").exists():
        raise SystemExit("Pass a built .lake/packages with Mathlib.Tactic.Linarith")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
    revision = subprocess.check_output(
        ["git", "-C", packages / "mathlib", "rev-parse", "HEAD"], text=True).strip()
    return env, revision


def replay(bench, decl):
    # Only needed to replay this fixture's one-line original proof under its
    # original binder names. The actual probe type always comes from Lean.
    namespace, name = decl.rsplit(".", 1)
    if namespace != "ParityPair" or not re.fullmatch(r"\w+", name):
        raise ValueError("unexpected benchmark target: " + decl)
    match = re.search(rf"^theorem {name}\s+((?:\([^()]*\)\s*)+):[^\n]*?:= (.+)$",
                      bench, re.MULTILINE)
    if not match:
        raise ValueError("unsupported syntax for proof replay: " + decl)
    intros = re.findall(r"\((\w+)\s*:", match[1])
    if len(intros) != match[1].count("("):
        raise ValueError("unsupported binder group: " + decl)
    return f"by intro {' '.join(intros)}; exact ({match[2]})"


def check(src, env, directory):
    path = directory / "Probe.lean"
    path.write_text(src)
    result = subprocess.run(["lean", "-j1", "-DmaxErrors=0", "--json", path], env=env, cwd=ROOT,
                            capture_output=True, text=True, timeout=150)
    if result.returncode not in (0, 1) or result.stderr:
        raise RuntimeError(f"Lean failed ({result.returncode}): {result.stderr}")
    messages = [json.loads(line) for line in result.stdout.splitlines()]
    errors = [m for m in messages if m["severity"] == "error"]
    if bool(errors) != bool(result.returncode):
        raise RuntimeError(f"Unexpected Lean exit: {result.returncode}")
    return errors, [m["data"] for m in messages if m["severity"] == "information"]


def run(directory, env, bench, targets):
    prefix = HEADER + bench + "\nopen ParityPair\n"
    candidates = {}
    lines = prefix.splitlines()
    for decl in targets:
        proof = replay(bench, decl)
        # A failed control means the replay adapter is broken. Do not score.
        lines.append(f"example : type_of% {decl} := {proof}")
        attempts = {"replay": proof, **{t: "by intros; " + t for t in NAMED + EXTRA}}
        attempts["refute"] = "by decide"
        for method, attempt in attempts.items():
            typ = f"(ppFalse% {decl})"
            if method == "refute":
                typ = f"¬ {typ}"
            name = f"probe_{len(candidates)}"
            line = f"theorem {name} : {typ} := {attempt}"
            lines.append(line)
            candidates[len(lines)] = (decl, method, name, line)
    errors, _ = check("\n".join(lines) + "\n", env, directory)
    failed, timedout = set(), set()
    for msg in errors:
        line = msg["pos"]["line"]
        data = msg["data"]
        if line not in candidates or any(marker in data.lower() for marker in
                ("unknown tactic", "unknown identifier", "unexpected token", "unknown constant")):
            raise RuntimeError(f"Broken probe or fixture at line {line}: {data}")
        failed.add(line)
        if "heartbeat" in data or "timeout" in data:
            timedout.add(line)
    # Re-check successes on their own. A failed Lean elaboration may have
    # installed an error-recovery declaration in the first environment.
    winners = [row for n, row in candidates.items() if n not in failed]
    final = prefix + "".join(f"{line}\n#print axioms {name}\n" for _, _, name, line in winners)
    errors, info = check(final, env, directory)
    if errors:
        raise RuntimeError(f"Final check failed: {errors}")
    for _, _, name, _ in winners:
        audits = [m for m in info if m.startswith(f"'{name}' ")]
        if len(audits) != 1:
            raise RuntimeError(f"Missing axiom report for {name}")
        if "does not depend on any axioms" not in audits[0]:
            match = re.search(r"depends on axioms: \[(.*?)\]", audits[0])
            if not match or set(match[1].split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
                raise RuntimeError(audits[0])
    rows = []
    for decl in targets:
        successes = [t for d, t, _, _ in winners if d == decl]
        positive = [t for t in successes if t in ["replay", *NAMED]]
        exploratory = [t for t in successes if t in EXTRA]
        # On these concrete declarations, a proof of ¬(∀ xs, False) rules
        # out empty premises. Do not count random candidates as evidence.
        if "refute" in successes and (positive or exploratory):
            raise RuntimeError(f"Contradictory certificates for {decl}")
        rows.append(dict(decl=decl,
                         status="empty" if positive else "inhabited" if "refute" in successes else "unknown",
                         closed_by=positive, refuted_by_decide="refute" in successes,
                         exploratory_closed_by=exploratory,
                         timeouts=[candidates[n][1] for n in sorted(timedout) if candidates[n][0] == decl]))
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="Lean project or its .lake/packages directory")
    args = parser.parse_args()
    packages = args.project / ".lake/packages"
    env, revision = setup((packages if packages.is_dir() else args.project).resolve(strict=True))
    bench, names = [(ROOT / n).read_bytes() for n in ("Bench.lean", "targets.txt")]
    targets = names.decode().splitlines()
    if not targets or len(set(targets)) != len(targets):
        raise ValueError("targets must be nonempty and unique")
    with tempfile.TemporaryDirectory() as folder:
        results = run(Path(folder), env, bench.decode(), targets)
    metadata = dict(tool="Independent vacuity probe inspired by ProofPatch §4.2",
                    official_proofpatch_run=False, reference="https://arxiv.org/pdf/2611.01357#page=9",
                    lean=subprocess.check_output(["lean", "--short-version"], cwd=ROOT, text=True).strip(),
                    mathlib=revision, bench_sha256=sha256(bench).hexdigest(),
                    targets_sha256=sha256(names).hexdigest(), max_heartbeats_per_attempt=BUDGET,
                    scored=["original proof replay", *NAMED, "decide on negation"],
                    exploratory_only=EXTRA)
    dest = HERE / "proofpatch-results.json"
    dest.write_text(json.dumps(dict(metadata=metadata, results=results), indent=2, ensure_ascii=False) + "\n")
    print(dest)
    for row in results:
        print(row["decl"], row["status"], row["closed_by"], row["exploratory_closed_by"])


if __name__ == "__main__":
    main()
