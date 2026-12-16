"""Independent checks using the quadrant of the unreduced phase."""
from math import isqrt
import unittest

if __package__:
    from .first_flip import first_flip
else:
    from first_flip import first_flip


def negative(m: int, t: int) -> bool:
    # floor(4 m t y) mod 4. No positive m*t lands on a quadrant boundary.
    p = 2 * m * t
    return (isqrt(5 * p * p) - p) % 4 in (1, 2)


class FirstFlipTests(unittest.TestCase):
    def test_direct_search(self):
        previous, m = 0, 1
        for k in range(1, 21):
            t = next(t for t in range(1, 10_000) if negative(m, t))
            self.assertEqual(first_flip(k), (m, t))
            previous, m = m, previous + m

    def test_large_boundary(self):
        for k in (199, 200):
            m, t = first_flip(k)
            self.assertGreater(t, 10**40)
            self.assertFalse(negative(m, t - 1))
            self.assertTrue(negative(m, t))

    def test_nonpositive_index(self):
        for k in (-1, 0):
            with self.assertRaises(ValueError):
                first_flip(k)


if __name__ == "__main__":
    unittest.main()
