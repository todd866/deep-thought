"""Audit the viscosity theorem in a prebuilt OpenAI Math environment."""
import argparse
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import tempfile

BASE = "OAI/MathematicalPhysics/NavierStokes/WholeSpace/"
PINS = {
    "Formulation.lean": "7fb5345666804822c54e8b851575672128acdc3ff53608f9377ee1353dbacce8",
    "FirstSingularities.lean": "3862d23d2c513896cc9e8f38d4945263a16854f8a49c96e663db7218101f6777",
}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("lean_root", type=Path, help="path to pinned openai/math/lean")
    root = ap.parse_args().lean_root
    for name, expected in PINS.items():
        if sha256((root/BASE/name).read_bytes()).hexdigest() != expected:
            raise ValueError("unexpected source for " + name)
    xs = [F(10203, 10000)**i for i in range(35)]
    if xs[0] != 1 or xs[-1] > 2 or F(101, 99)**35 <= 2:
        raise ValueError("range check failed")
    if any(101*x >= 99*y for i, x in enumerate(xs) for y in xs[i+1:]):
        raise ValueError("closed bands overlap")
    source = Path(__file__).with_name("ViscosityBands.lean").read_text()
    names = re.findall(r"^theorem (\w+)", source, re.M)
    if len(names) != 8 or not {"thirty_five", "no_thirty_six"} <= set(names):
        raise ValueError("unexpected theorem list")
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder)/"AuditBands.lean"
        path.write_text(source + "\n" + "".join(
            "#print axioms ViscosityBands." + name + "\n" for name in names))
        result = subprocess.run(["lake", "env", "lean", "-j1", "-DwarningAsError=true", str(path)],
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(result.stdout, end="")
    result.check_returncode()
    for name in names:
        match = re.search(r"'ViscosityBands\." + name + r"' depends on axioms: \[([^\]]*)\]",
                          result.stdout)
        if not match or set(re.split(r",\s*", match[1])) - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError("unexpected axiom report for " + name)
    print("8 Lean checks and 595 exact band comparisons passed.")


if __name__ == "__main__":
    main()
