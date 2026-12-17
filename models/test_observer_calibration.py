from fractions import Fraction as F
import unittest

from observer_calibration import hit, trials


class Calibration(unittest.TestCase):
    def test_flat_density(self):
        for i in range(17):
            self.assertEqual(hit(3, F(i, 32)), F(1, 4))

    def test_edge_identity(self):
        # At threshold E[(u·x)+] obeys a two-dimension recurrence.
        p = F(1, 4)
        for d in range(3, 80, 2):
            self.assertEqual(hit(d, F(1, 2)), p)
            p *= F(d, d+1)

    def test_trial_cutoffs(self):
        for r, k in [(F(3, 8), 1602), (F(7, 16), 186), (F(1, 2), 44)]:
            p = hit(257, r)
            self.assertEqual(trials(p), k)
            self.assertGreater((1-p)**(k-1), F(1, 3))
            self.assertLessEqual((1-p)**k, F(1, 3))

    def test_monotone(self):
        for d in (5, 17, 65):
            p = [hit(d, F(i, 32)) for i in range(17)]
            self.assertTrue(all(a < b for a, b in zip(p, p[1:])))


if __name__ == "__main__":
    unittest.main()
