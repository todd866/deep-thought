from pathlib import Path
import re, subprocess, sys, unittest

try:
    from atlas.parity_export import CASES, export_lean
except ImportError:
    from parity_export import CASES, export_lean

PAIR = re.compile(r"\((\d+), (true|false)\)")
SCRIPT = Path(__file__).with_name("parity_export.py")

def parse_def(src: str, name: str) -> list[tuple[int, int]]:
    line = next(l for l in src.splitlines() if l.startswith(f"def {name} : List (Nat × Bool) := "))
    return [(int(m), int(b == "true")) for m, b in PAIR.findall(line)]

class ParityExportTest(unittest.TestCase):
    def test_cases_and_witness_invariants(self):
        for rows in CASES.values():
            src = export_lean(iter(rows))
            self.assertTrue(src.startswith("import ParityProof\nopen DeepThought.ParityProof\n"))
            self.assertIn("theorem rejected (f : Nat → Bool) (zero : f 0 = false)", src)
            self.assertIn("refute rows witness (by decide) (by decide) f zero linear", src)
            got_rows, witness = parse_def(src, "rows"), parse_def(src, "witness")
            self.assertEqual(got_rows, rows)
            self.assertTrue(all(r in got_rows for r in witness))
            mask = sign = 0
            for m, s in witness:
                mask ^= m; sign ^= s
            self.assertEqual((mask, sign), (0, 1))
        self.assertEqual(max(m.bit_length() for m, _ in CASES["large-1000"]), 1000)

    def test_rejects_satisfiable_and_untrusted(self):
        for bad in ([], [(11, 0), (21, 0), (38, 0), (56, 0)], [("0); --", 1)], [(1, "1")], [(True, 1)], [(-1, 1)]):
            with self.assertRaises(ValueError):
                export_lean(bad)

    def test_cli(self):
        for name in CASES:
            out = subprocess.check_output([sys.executable, str(SCRIPT), name], text=True)
            self.assertEqual(out, export_lean(CASES[name]))
        bad = subprocess.run([sys.executable, str(SCRIPT), "bad"], capture_output=True, text=True)
        self.assertEqual((bad.returncode, bad.stdout), (2, ""))

if __name__ == "__main__":
    unittest.main()
