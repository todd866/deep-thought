"""Exact suffix-gap and constant-drift collision checks for x -> (x + 2*b) / 3."""
from fractions import Fraction
from itertools import product
import unittest


def run(word, err=Fraction(0)):
    x = Fraction(0)
    for bit in word:
        x = (x + 2 * bit) / 3 + err
    return x


class SuffixNoiseTest(unittest.TestCase):
    def test_suffix_gaps_and_constant_error_collisions(self):
        for n in range(1, 10):
            ordered = sorted((run(w), w) for w in product((0, 1), repeat=n))
            self.assertEqual(len(ordered), 2**n)
            self.assertTrue(all(x0 < x1 for (x0, _), (x1, _) in zip(ordered, ordered[1:])))
            for k in range(1, n + 1):
                cross = [
                    (x1 - x0, (x0, u), (x1, v))
                    for (x0, u), (x1, v) in zip(ordered, ordered[1:])
                    if u[-k:] != v[-k:]
                ]
                gap = min(d for d, _, _ in cross)
                expected_gap = Fraction(1, 3**k) + Fraction(1, 3**n)
                self.assertEqual(gap, expected_gap)

                minimizers = [(a, b) for d, a, b in cross if d == gap]
                self.assertEqual(len(minimizers), 2 ** (k - 1))

                err = Fraction(3 ** (n - k) + 1, 3 * (3**n - 1))
                sub = err - Fraction(1, 3 ** (n + 1))
                for (x0, u), (x1, v) in minimizers:
                    self.assertEqual(u[: n - k + 1], (1,) * (n - k) + (0,))
                    self.assertEqual(v[: n - k + 1], (0,) * (n - k) + (1,))
                    self.assertEqual(u[n - k + 1 :], v[n - k + 1 :])
                    left, right = run(u, err), run(v, -err)
                    self.assertEqual(left, right)
                    self.assertEqual(left, (x0 + x1) / 2)
                    self.assertLess(run(u, sub), run(v, -sub))


if __name__ == "__main__":
    unittest.main()
