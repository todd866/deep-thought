"""Check optimal designs against all pairs of early commands and extreme errors."""
from fractions import Fraction as F
from itertools import combinations, product
import unittest

if __package__:
    from .phase_probe import LIFTS, centers, decode, design, distance, trace
else:
    from phase_probe import LIFTS, centers, decode, design, distance, trace


def margin(word, delta):
    y = centers(word)
    radii = (4*delta, 3*delta, 8*delta)
    return min((distance(y[i], y[j])-radii[i]-radii[j])/2
               for i, j in combinations(range(3), 2))


class ProbeTests(unittest.TestCase):
    def test_grid_optimum(self):
        for n in range(1, 16):
            words = [(F(a, n), F(b, n), F(0)) for a, b in product(range(n), repeat=2)]
            for delta in (F(0), F(1, 100), F(1, 36), F(1, 30)):
                best = max(margin(p, delta) for p in words)
                word = design(n, delta)
                self.assertEqual(word is not None, best > 0)
                if best > 0:
                    self.assertTrue(all(n*p in range(n) for p in word))
                    self.assertEqual(margin(word, delta), best)
                    self.assertIsNone(design(n, delta, best))
                    self.assertIsNotNone(design(n, delta, best-F(1, 100000)))

    def test_ninth_turn(self):
        word = design(9)
        self.assertEqual(word, (F(1, 9), 0, 0))
        self.assertEqual(centers(word), (F(2, 9), F(8, 9), F(5, 9)))
        self.assertEqual(len(decode(F(1, 18), word, eta=F(1, 6))), 2)
        self.assertIsNone(design(9, F(1, 36)))
        self.assertEqual(design(9, F(1, 37)), word)

    def test_uncertain_pulses(self):
        delta, eta = F(1, 80), F(1, 30)
        for n in (8, 9, 10, 12, 17):
            word = design(n, delta, eta)
            self.assertIsNotNone(word)
            for rule in LIFTS:
                for signs in product((-1, 1), repeat=4):
                    actual = [v+s*delta for v, s in zip(word, signs)]
                    y = trace(rule, actual)[-1]+signs[-1]*eta
                    self.assertEqual(decode(y, word, delta, eta), (rule,))

    def test_half_turn_pair(self):
        results = [trace(r, [F(1, 2), 0, 0])[1:] for r in LIFTS]
        self.assertEqual(results, [(F(1, 2), 0), (F(1, 2), F(1, 2)), (0, F(1, 2))])
        for n in (2, 6):
            self.assertIsNone(design(n))
