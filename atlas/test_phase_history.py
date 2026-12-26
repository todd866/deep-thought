from collections import defaultdict
from fractions import Fraction
from itertools import product
import unittest

def law(mean):
    m = Fraction(mean)
    return ((1, (1 + m) / 2), (-1, (1 - m) / 2))

def trajectory_dist(pA, pB, pC, r, reset_a=False, i=1, j=1):
    dist = defaultdict(Fraction)
    lA, lB, lC, lR = law(pA**i), law(pB**i), law(pC**i), law(r)
    lA2 = law(0) if reset_a else law(pA**j)
    for a0, b0, c0 in product((-1, 1), repeat=3):
        for (mA1, qA1), (mB1, qB1), (mC1, qC1) in product(lA, lB, lC):
            a1, b1, c1 = a0 * mA1, b0 * mB1, c0 * mC1
            for (mA2, qA2), (mB2, qB2), (mC2, qC2) in product(lA2, law(pB**j), law(pC**j)):
                a2, _, c2 = a1 * mA2, b1 * mB2, c1 * mC2
                w = Fraction(1, 8) * qA1 * qB1 * qC1 * qA2 * qB2 * qC2
                for (e0, q0), (e1, q1), (e2, q2) in product(lR, lR, lR):
                    dist[(e0 * a0 * b0, e1 * b1 * c1, e2 * c2 * a2)] += w * q0 * q1 * q2
    return dist

class TestHiddenSignTrajectory(unittest.TestCase):
    def test_distribution_identities(self):
        pA, pB, pC, r = Fraction(-3, 5), Fraction(-2, 5), Fraction(4, 7), Fraction(3, 4)
        moment = lambda d: sum(y0 * y1 * y2 * p for (y0, y1, y2), p in d.items())
        dist = trajectory_dist(pA, pB, pC, r)
        self.assertEqual(sum(dist.values()), 1)
        self.assertEqual(moment(dist), r**3 * pA**2 * pB * pC)
        for i, j in ((0, 1), (1, 2), (0, 2)):
            for pair in product((-1, 1), repeat=2):
                self.assertEqual(sum(p for y, p in dist.items() if (y[i], y[j]) == pair), Fraction(1, 4))
        for killed in (trajectory_dist(pA, pB, pC, r, reset_a=True), trajectory_dist(0, pB, pC, r)):
            self.assertEqual((moment(killed), len(killed), set(killed.values())), (0, 8, {Fraction(1, 8)}))

    def test_gap_ambiguity_and_recovery(self):
        a, b, c, r = map(Fraction, ("1/2", "1/2", "1/4", "3/4"))
        def obs(b, c, i, j):
            d = trajectory_dist(a, b, c, r, i=i, j=j)
            signal = r**3*(a*b)**i*(a*c)**j
            for (x, y, z), p in d.items():
                self.assertEqual(8*p, 1 + signal*x*y*z)
            return d
        self.assertEqual(obs(b, b, 1, 3), obs(b, b, 2, 2))
        self.assertEqual(obs(b, c, 4, 1), obs(b, c, 1, 3))
        self.assertNotEqual(obs(c, b, 4, 1), obs(c, b, 1, 3))


if __name__ == "__main__":
    unittest.main()
