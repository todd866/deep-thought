# atlas/test_parity_query.py
from itertools import combinations, product
from pathlib import Path
from random import Random
import re
import subprocess
import sys
import unittest

try:
    from atlas.parity_export import export_lean
    from atlas.parity_query import CASES, classify, export_query
except ImportError:
    from parity_export import export_lean
    from parity_query import CASES, classify, export_query

PAIR = re.compile(r"\((\d+), (true|false)\)")
FORCED_RE = re.compile(
    r"^theorem answer : Forced rows (\d+) (true|false) := "
    r"forceBit rows witness (\d+) (true|false) (\d+) \(by decide\) \(by decide\) \(by decide\)$",
    re.M,
)
OPEN_RE = re.compile(
    r"^theorem answer : OpenBit rows (\d+) := "
    r"openBit rows (\d+) (\d+) (\d+) \(by decide\) \(by decide\) \(by decide\) \(by decide\)$",
    re.M,
)
SCRIPT = Path(__file__).with_name("parity_query.py")


def parity(word: int, mask: int) -> int:
    return (word & mask).bit_count() & 1


def satisfied(rows: list[tuple[int, int]], word: int) -> bool:
    return all(parity(word, m) == s for m, s in rows)


def xor_rows(rows: list[tuple[int, int]]) -> tuple[int, int]:
    mask = sign = 0
    for m, s in rows:
        mask ^= m
        sign ^= s
    return mask, sign


def kinds(width: int) -> list[tuple[int, int]]:
    return [(m, s) for m in range(1 << width) for s in (0, 1)]


def parse_def(src: str, name: str) -> list[tuple[int, int]]:
    prefix = f"def {name} : List (Nat × Bool) := "
    line = next(l for l in src.splitlines() if l.startswith(prefix))
    return [(int(m), int(b == "true")) for m, b in PAIR.findall(line)]


def check_against_sols(case: unittest.TestCase, rows: list[tuple[int, int]], q: int, sols: list[int]) -> None:
    res = classify(rows, q)
    if not sols:
        case.assertEqual(res.status, "inconsistent")
        case.assertIsNone(res.value)
        case.assertIsNone(res.word)
        case.assertIsNone(res.words)
        case.assertTrue(res.subset)
        case.assertEqual(xor_rows([rows[i] for i in res.subset]), (0, 1))
        return
    vals = {parity(x, q) for x in sols}
    if len(vals) == 1:
        expected = next(iter(vals))
        case.assertEqual(res.status, "forced")
        case.assertEqual(res.value, expected)
        case.assertIsNone(res.words)
        case.assertIsNotNone(res.subset)
        case.assertEqual(xor_rows([rows[i] for i in res.subset]), (q, expected))
        case.assertIsNotNone(res.word)
        case.assertTrue(satisfied(rows, res.word))
        case.assertEqual(parity(res.word, q), expected)
    else:
        case.assertEqual(res.status, "open")
        case.assertIsNone(res.value)
        case.assertIsNone(res.subset)
        case.assertIsNone(res.word)
        case.assertIsNotNone(res.words)
        u, v = res.words
        case.assertTrue(satisfied(rows, u))
        case.assertTrue(satisfied(rows, v))
        case.assertEqual((parity(u, q), parity(v, q)), (0, 1))


def check_export(case: unittest.TestCase, rows: list[tuple[int, int]], q: int) -> str:
    res = classify(rows, q)
    src = export_query(iter(rows), q)
    if res.status == "inconsistent":
        case.assertEqual(src, export_lean(rows))
        case.assertTrue(src.startswith("import ParityProof\nopen DeepThought.ParityProof\n"))
        return src
    case.assertTrue(
        src.startswith("import ParityQuery\nopen DeepThought.ParityProof DeepThought.ParityQuery\n")
    )
    case.assertEqual(parse_def(src, "rows"), rows)
    if res.status == "forced":
        witness = parse_def(src, "witness")
        case.assertTrue(all(r in rows for r in witness))
        case.assertEqual(xor_rows(witness), (q, res.value))
        m = FORCED_RE.search(src)
        case.assertIsNotNone(m)
        q1, b1, q2, b2, w_str = m.groups()
        b = "true" if res.value else "false"
        case.assertEqual((int(q1), b1, int(q2), b2), (q, b, q, b))
        w = int(w_str)
        case.assertTrue(satisfied(rows, w))
        case.assertEqual(parity(w, q), res.value)
    else:
        case.assertNotIn("def witness", src)
        m = OPEN_RE.search(src)
        case.assertIsNotNone(m)
        q1, q2, u_str, v_str = m.groups()
        case.assertEqual((int(q1), int(q2)), (q, q))
        u, v = int(u_str), int(v_str)
        case.assertTrue(satisfied(rows, u))
        case.assertTrue(satisfied(rows, v))
        case.assertEqual((parity(u, q), parity(v, q)), (0, 1))
    return src


class ParityQueryTest(unittest.TestCase):
    def test_exhaustive_small_brute_force(self):
        for width, lengths, q_bits in ((0, range(4), 2), (1, range(4), 2), (2, range(4), 3), (3, range(3), 3)):
            total_bits = max(width, q_bits)
            row_pool = kinds(width)
            for length in lengths:
                for chosen in product(row_pool, repeat=length):
                    rows = list(chosen)
                    sols = [x for x in range(1 << total_bits) if satisfied(rows, x)]
                    for q in range(1 << q_bits):
                        check_against_sols(self, rows, q, sols)

    def test_exhaustive_subsets(self):
        pool = kinds(2)
        for size in range(len(pool) + 1):
            for chosen in combinations(pool, size):
                rows = list(chosen)
                sols = [x for x in range(4) if satisfied(rows, x)]
                for q in range(4):
                    check_against_sols(self, rows, q, sols)

    def test_seeded_random_and_export(self):
        rng = Random(20261217)
        for _ in range(400):
            width = rng.randrange(6)
            q_width = rng.randrange(1, 7)
            pool = kinds(width)
            rows = [rng.choice(pool) for _ in range(rng.randrange(7))]
            q = rng.randrange(1 << q_width)
            total_bits = max(width, q_width)
            sols = [x for x in range(1 << total_bits) if satisfied(rows, x)]
            check_against_sols(self, rows, q, sols)
            check_export(self, rows, q)

    def test_named_cases_and_vacuous_guard(self):
        self.assertEqual(CASES["ring"], ([(49, 0), (194, 0), (772, 0), (3080, 0)], 15))
        self.assertEqual(CASES["filled"][0][-2:], [(4099, 1), (4108, 0)])
        self.assertEqual(CASES["inconsistent"][0][-1], (15, 0))

        self.assertEqual(classify(*CASES["ring"]).status, "open")
        filled = classify(*CASES["filled"])
        self.assertEqual((filled.status, filled.value), ("forced", 1))
        self.assertEqual(classify(*CASES["inconsistent"]).status, "inconsistent")

        # Audit runs first: inconsistent rows never yield vacuous forced/open.
        self.assertEqual(classify(CASES["inconsistent"][0], 0).status, "inconsistent")
        self.assertEqual(classify(CASES["inconsistent"][0], 1 << 20).status, "inconsistent")

        for rows, q in CASES.values():
            check_export(self, rows, q)

    def test_edge_cases_and_large_masks(self):
        check_export(self, [], 0)
        check_export(self, [], 5)
        big = (1 << 500) | 3
        check_export(self, [(big, 1), (3, 0)], 1 << 500)
        check_export(self, [(big, 1)], 1 << 500)

    def test_validation_and_iterators(self):
        rows, q = CASES["filled"]
        self.assertEqual(classify(iter(rows), q), classify(rows, q))
        for bad_q in (-1, True, False, 1.0, "15", None):
            with self.assertRaises(ValueError):
                classify(rows, bad_q)
            with self.assertRaises(ValueError):
                export_query(CASES["inconsistent"][0], bad_q)
        for bad_rows in ([(-1, 0)], [(True, 0)], [(1, 2)], [("0); --", 1)]):
            with self.assertRaises(ValueError):
                export_query(bad_rows, 0)

    def test_cli(self):
        for name, (rows, q) in CASES.items():
            out = subprocess.check_output([sys.executable, str(SCRIPT), name], text=True)
            self.assertEqual(out, export_query(rows, q))
        for bad_args in ([], ["bad"], ["ring", "filled"]):
            proc = subprocess.run([sys.executable, str(SCRIPT), *bad_args], capture_output=True, text=True)
            self.assertEqual((proc.returncode, proc.stdout), (2, ""))


if __name__ == "__main__":
    unittest.main()
