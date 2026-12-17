from fractions import Fraction
from random import Random
import unittest

from observer_search import bad_count, evade


class Silence(unittest.TestCase):
    def test_completions(self):
        for d in range(1, 11):
            for delta in (Fraction(1, 4), Fraction(1, 2), Fraction(1, 3)):
                bad = sum(abs(d-2*s.bit_count()) > delta*d for s in range(1 << d))
                self.assertEqual(bad, bad_count(d, delta))
                for k in range(1, min(20, 1 << d)+1):
                    x = evade(d, range(k), delta)
                    self.assertEqual(x is None, k*bad >= 1 << d)
                    if x is not None:
                        for u in range(k):
                            self.assertLessEqual(abs(d-2*(u^x).bit_count()), delta*d)

    def test_large_silent_path(self):
        rng = Random(42)
        probes = [rng.getrandbits(1024) for _ in range(256)]
        x = evade(1024, probes, Fraction(1, 4))
        self.assertIsNotNone(x)
        self.assertLessEqual(max(abs(1024-2*(x^u).bit_count()) for u in probes), 256)

    def test_overlap_is_not_coverage(self):
        self.assertIsNone(evade(2, [0, 0], Fraction(1, 4)))
        self.assertEqual(2 - 2*(0^1).bit_count(), 0)


if __name__ == "__main__":
    unittest.main()
