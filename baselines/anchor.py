#!/usr/bin/env python3
"""Run Anchor's #anchor_json against Bench.lean in an isolated temporary directory.

Usage: python3 baselines/anchor.py <Lean project> [--source /path/to/anchor]
The project supplies an already-built .lake/packages with Mathlib and Plausible.
The optional local git checkout avoids downloading four small upstream files.
No Lake updates, dependency builds or edits to either checkout are performed.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
from urllib.request import urlopen


ROOT = Path(__file__).resolve().parents[1]
REV = "5a620746aac775396315b764c63ff39df5fd82af"
UPSTREAM = "https://github.com/jonwashburn/anchor"
TOOLCHAIN = "v4.36.0"
# Dependency order of Anchor.Command. No census, examples, CLI or supplied proofs.
MODULES = {
    "Core": "e94f55c1800259235c85237ff939328aaa121f4f22522aa5a88e3929beee7d65",
    "Extract": "80624c636ecd18225d4dc0bb21357c634befddc40853b37816f8163c087c15c8",
    "Synth": "d8339e2f39f5329d04488cdb9e8ad6de74d9e27f4c02110b7a6cbf9719444144",
    "Command": "3c6221062dca52225f351714719b93789152dbaeeab6dbe457f511ac7a1f63fa",
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def source_bytes(module, checkout):
    path = f"Anchor/{module}.lean"
    if checkout:
        data = subprocess.check_output(["git", "-C", checkout, "show", f"{REV}:{path}"])
    else:
        url = f"https://raw.githubusercontent.com/jonwashburn/anchor/{REV}/{path}"
        with urlopen(url, timeout=30) as response:
            data = response.read()
    if sha(data) != MODULES[module]:
        raise ValueError(f"Unexpected contents of {path} at {REV}")
    if module == "Synth":
        # Lean 4.36 removed String.trim. These two calls only parse Plausible output.
        data = data.replace(b"line.trim.splitOn", b"line.trimAscii.toString.splitOn")
        data = data.replace(b"val.trim)", b"val.trimAscii.toString)")
        if sha(data) != "a77db33a4269c1c1dc57961d2af5a56d3eb84db9a3b5aebbe4a4f2f87bdcdb82":
            raise ValueError("Anchor compatibility edit changed")
    return data


def classify(report):
    # Anchor's top-level verdict also covers relevance of individual hypotheses.
    if not report["supported"]:
        return "unsupported"
    v, nv = report["vacuous"]["status"], report["nonvacuous"]["status"]
    if v == nv == "proved":
        raise ValueError(f"Contradictory outcomes for {report['decl']}")
    if v == "proved":
        return "empty"
    if nv == "proved":
        return "inhabited"
    if v == nv == "skipped":
        return "skipped"
    return "unknown"


def run(args, work):
    packages = (args.project / ".lake/packages").resolve(strict=True)
    dependencies = {}
    for name in ("mathlib", "plausible"):
        package = packages / name
        dependencies[name] = subprocess.check_output(
            ["git", "-C", package, "rev-parse", "HEAD"], text=True
        ).strip()
    manifest = json.loads((packages / "mathlib/lake-manifest.json").read_text())
    libs = [packages / name / ".lake/build/lib/lean" for name in
            ["mathlib"] + [p["name"] for p in manifest["packages"]]]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [work] + libs)))

    def lean(*opts):
        return subprocess.check_output(
            ["lean", f"+{TOOLCHAIN}", "-j1", *opts], cwd=work, env=env,
            text=True, timeout=300,
        )

    bench = (ROOT / "Bench.lean").read_bytes()
    targets = (ROOT / "targets.txt").read_bytes()
    names = targets.decode().splitlines()
    if (not names or len(set(names)) != len(names) or
            not all(re.fullmatch(r"[a-zA-Z_]\w*(?:\.[a-zA-Z_]\w*)*", n) for n in names)):
        raise ValueError("Expected distinct Lean identifiers in targets.txt")

    (work / "Anchor").mkdir()
    for module in MODULES:
        path = f"Anchor/{module}"
        (work / f"{path}.lean").write_bytes(source_bytes(module, args.source))
        lean("-DautoImplicit=false", "-o", f"{path}.olean", f"{path}.lean")
    # Import the unchanged benchmark as its own module, independent of Anchor's imports.
    (work / "Bench.lean").write_bytes(bench)
    lean("-o", "Bench.olean", "Bench.lean")
    commands = "".join(f"#anchor_json {name}\n" for name in names)
    (work / "Run.lean").write_text("import Bench\nimport Anchor.Command\n" + commands)
    reports = [json.loads(line) for line in lean("Run.lean").splitlines() if line.startswith("{")]
    if [r["decl"] for r in reports] != names:
        raise ValueError("Missing, duplicated or out-of-order Anchor reports")

    return {
        "metadata": {
            "upstream": UPSTREAM, "revision": REV,
            "upstream_toolchain": "v4.27.0-rc1", "toolchain": TOOLCHAIN,
            "dependencies": dependencies,
            "compatibility": "Anchor/Synth.lean:317-318 String.trim to trimAscii.toString in parseCounterexample only",
            "command": "#anchor_json", "options": "upstream default search budgets, no supplied witnesses",
            "bench_sha256": sha(bench), "targets_sha256": sha(targets),
        },
        "results": [{"decl": r["decl"], "status": classify(r), "report": r} for r in reports],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path)
    parser.add_argument("--source", type=Path)
    parser.add_argument("--output", type=Path, default=Path(__file__).with_name("anchor-results.json"))
    args = parser.parse_args()
    try:
        with tempfile.TemporaryDirectory(prefix="anchor-") as temp:
            result = run(args, Path(temp))
    except subprocess.CalledProcessError as exc:
        if exc.output:
            print(exc.output)
        raise
    args.output.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n")
    for row in result["results"]:
        print(row["decl"], row["status"], row["report"]["verdict"])
