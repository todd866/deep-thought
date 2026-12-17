from fractions import Fraction as F
import unittest

if __package__:
    from . import square_direction as sense
    from .test_square_rotations import law as grid
else:
    import square_direction as sense
    from test_square_rotations import law as grid


def mixture(xs, drift, ticks):
    out = {}
    for x in xs:
        for word, p in sense.law((1+x)/4, (1-x)/4, 2, drift, ticks).items():
            out[word] = out.get(word, 0)+p/len(xs)
    return out


class DirectionTests(unittest.TestCase):
    def test_independent_grid_and_sign(self):
        left = (F(3, 10), F(4, 10))
        right = (F(1, 2), F(0))
        for direction in (-1, 1):
            drift = F(direction, 20)
            a, b = [mixture(xs, drift, (0, 1, 2)) for xs in (left, right)]
            self.assertEqual(a, grid(left, 2, drift, (0, 1, 2), 40))
            self.assertEqual(a[1, 0, 1]-b[1, 0, 1], F(direction, 800))
            self.assertEqual(mixture(left, drift, (0, 2)), mixture(right, drift, (0, 2)))

    def test_sign_average_all_words(self):
        for ticks in (range(10), (0, 2, 3, 6, 9)):
            laws = []
            for xs in ((F(3, 10), F(4, 10)), (F(1, 2), F(0))):
                a, b = [mixture(xs, F(s, 80), ticks) for s in (-1, 1)]
                laws.append({k: a.get(k, 0)+b.get(k, 0) for k in a.keys()|b.keys()})
            self.assertEqual(*laws)

    def test_bound(self):
        for d in range(2, 15):
            shift = F(1, 2**(d+8))
            lo, hi = sense.gap_interval(d, shift)
            self.assertLessEqual(hi, -sense.lower(d, shift))
            self.assertEqual(sense.gap_interval(d, -shift), (-hi, -lo))
