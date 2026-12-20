"""Exact Fraction checks for toleranced simplex cost thresholds."""
from fractions import Fraction as Q
import unittest

GAMMA = Q(1)
RHOS = (Q(0), Q(1, 2), Q(9, 10), Q(1))
TAUS = (Q(0), Q(1, 10), Q(1, 2), Q(1))


def threshold(n, rho, delta, tau):
    return n * (2 * GAMMA - rho * delta) + tau


def effective_rho(n, rho, delta, tau):
    return max(Q(0), rho - tau / (n * delta))


class ToleranceTest(unittest.TestCase):
    def test_threshold_vs_collapsed_and_effective_fraction(self):
        cases = 0
        for n in range(2, 101):
            collapsed = 2 * GAMMA * n
            for rho in RHOS:
                for delta in (Q(0), Q(1, n * n), Q(1, n), Q(1), Q(2)):
                    for tau in TAUS:
                        cases += 1
                        thr = threshold(n, rho, delta, tau)
                        self.assertEqual(collapsed - thr, n * rho * delta - tau)
                        self.assertEqual(collapsed <= thr, n * rho * delta <= tau)
                        if delta == 0:
                            self.assertEqual(thr, collapsed + tau)
                        else:
                            eff = effective_rho(n, rho, delta, tau)
                            self.assertTrue(0 <= eff <= rho)
                            self.assertEqual(eff == 0, collapsed <= thr)
                            self.assertEqual(n * (2 * GAMMA - eff * delta), min(thr, collapsed))
                            self.assertEqual(collapsed - min(thr, collapsed), n * eff * delta)
                            if tau == 0:
                                self.assertEqual(eff, rho)
        self.assertEqual(cases, 99 * len(RHOS) * 5 * len(TAUS))

    def test_critical_and_decaying_regimes(self):
        for n in range(2, 101):
            eff_crit = effective_rho(n, Q(9, 10), Q(1, n), Q(1, 10))
            self.assertEqual((eff_crit, eff_crit ** 2), (Q(4, 5), Q(64, 100)))
            self.assertEqual(effective_rho(n, Q(9, 10), Q(1, n * n), Q(1, 10)) == 0, n >= 9)
            self.assertEqual(effective_rho(n, Q(9, 10), Q(1, n), Q(1)), Q(0))


if __name__ == "__main__":
    unittest.main()
