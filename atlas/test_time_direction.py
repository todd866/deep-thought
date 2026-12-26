"""Compare directed rings, reversal orbits, and two direction-selecting codes."""
from itertools import product
from math import comb, gcd
import unittest

from test_circular_order import build_trace, min_rotation, burnside_necklaces


def burnside_unoriented(n: int) -> int:
    # Dihedral orbits of {0,1}^n under rotation + reversed complement; 0^n merges with 1^n.
    rev_fixed = 0 if n % 2 else (n // 2) * (1 << (n // 2))
    return (n * burnside_necklaces(n) + rev_fixed) // (2 * n)


def counts(n):
    all_words = burnside_necklaces(n)
    fixed = 1 + (0 if n % 2 else 2**(n//2-1))
    paired = (all_words-1-fixed)//2
    cycles = [gcd(n, i) for i in range(n)]
    balanced = sum(comb(g, g//2) for g in cycles if g % 2 == 0)//n
    return all_words-1, fixed, paired+fixed, paired, (all_words-balanced)//2-1


class Direction(unittest.TestCase):
    def test_enumerate(self):
        for n in range(1, 13):
            records = {}
            for bits in product((0, 1), repeat=n-1):
                key = min_rotation(build_trace(bits))
                frame = min_rotation((1,) + bits)
                self.assertEqual(records.setdefault(key, frame), frame)
            reverse = {x: min_rotation(x[::-1]) for x in records}
            self.assertEqual(set(reverse.values()), set(records))
            pairs = {min(x, y) for x, y in reverse.items()}
            self.assertEqual(len(pairs), burnside_unoriented(n))
            majority = set()
            for x, word in records.items():
                mate = min_rotation(tuple(1-b for b in reversed(word)))
                self.assertEqual(records[reverse[x]], mate if any(mate) else word)
                if n < 2*sum(word) < 2*n:
                    majority.add(x)
            self.assertTrue(majority.isdisjoint(reverse[x] for x in majority))
            self.assertEqual(counts(n), (len(records), sum(x == y for x, y in reverse.items()),
                             len(pairs),
                             sum(x < y for x, y in reverse.items()), len(majority)))

    def test_forty(self):
        self.assertEqual(counts(40), (27487816991, 524289, 13744170640, 13743646351, 12020824565))


if __name__ == "__main__":
    unittest.main()
