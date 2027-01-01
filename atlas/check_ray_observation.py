"""Verify the observer adapter against an existing pinned OpenAI Lean checkout.

Run inside the prebuilt Lean project. Argument is the path to openai/math/lean.
No network, implicit builds, challenge imports or generated axioms.
"""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import tempfile

BASE = "OAI/MathematicalPhysics/NavierStokes/WholeSpace/"
NS = "OAI.MathematicalPhysics.NavierStokes.WholeSpace"
PINS = {
    BASE+"Formulation.lean": "7fb5345666804822c54e8b851575672128acdc3ff53608f9377ee1353dbacce8",
    BASE+"FirstSingularities.lean": "3862d23d2c513896cc9e8f38d4945263a16854f8a49c96e663db7218101f6777",
    "ComparatorChallenges/NavierStokesPrescribedBlowup.lean":
        "cd70f2fba4555e1265b78e95fbd29bd86ced149e78f51b766208485d47546598",
}


def header(s):
    name = "theorem alternate_on_ray"
    if s.count(name) != 1:
        raise ValueError(name)
    return s.split(name)[1].split(" := by",1)[0]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("lean_root", type=Path)
    ap.add_argument("--apply", action="store_true",
                    help="Also require the existing FirstSingularities module and apply its theorem")
    args = ap.parse_args()
    headers = []
    for name, expected in PINS.items():
        data = (args.lean_root/name).read_bytes()
        if hashlib.sha256(data).hexdigest()!=expected:
            raise ValueError("wrong source hash for "+name)
        if "Formulation" not in name:
            headers.append(header(data.decode()))
    if headers[0]!=headers[1]:
        raise ValueError("comparator and solution signatures differ")
    # Only the binder list and conclusion are reused. Read no comparator proof.
    binders, result = headers[0].split(" :\n    ∃",1)
    # Alpha-rename only unused proof binders in the generated forall.
    binders = re.sub(r"\((hB|hG|hp'?|hd|ht) :", r"(_\1 :", binders)
    adapter = Path(__file__).with_name("RayObservation.lean").read_text()
    pre = f"import {NS}.FirstSingularities\n" if args.apply else ""
    check = ("\nnamespace "+NS+"\nopen Set _root_.MeasureTheory\nopen scoped ContDiff ENNReal\n"
             "example : RayObservation.RayLaw = (∀ "+binders+",\n    ∃"+result+") := rfl\n")
    if args.apply:
        check += ("theorem checkedRayLaw : RayObservation.RayLaw := alternate_on_ray\n"
                  "#check RayObservation.no_threshold checkedRayLaw\n#print axioms checkedRayLaw\n")
    check += "end "+NS+"\n"
    names = re.findall(r"^theorem (\w+)",adapter,re.M)
    check += "".join("#print axioms RayObservation."+name+"\n" for name in names)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory)/"AuditRay.lean"
        path.write_text(pre+adapter+check)
        out = subprocess.run(["lake", "env", "lean", "-j1", "-DwarningAsError=true", str(path)],
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(out.stdout, end="")
    out.check_returncode()
    if "sorryAx" in out.stdout or any("'RayObservation."+name+"'" not in out.stdout for name in names):
        raise ValueError("incomplete audit or placeholder")
    print(len(names), "adapter theorems checked. Pinned signatures match.",
          "Applied upstream theorem." if args.apply else "Conditional on RayLaw.")


if __name__=="__main__":
    main()
