"""Finite-difference and exact Fraction checks for repulsive phase-ODE gain."""
from fractions import Fraction
import math
import unittest

LAM = math.log(2) / 2
SQRT99 = math.sqrt(99)
RS = [Fraction(2**t, 99 + 2**t) for t in range(12)]
ONES = [Fraction(0)]
for _r in RS:
    ONES.append((ONES[-1] + 2 * _r) / 3)


def theta(t, omega, sign):
    return omega * t + sign * math.atan(math.exp(LAM * t) / SQRT99)


class PhaseOdeTest(unittest.TestCase):
    def test_repulsive_ode_finite_differences(self):
        h = 1e-5
        for omega in (-1.3, 0.0, 0.75, 3.2):
            for t in (-2.5, -0.5, 0.0, 0.8, 2.5, 6.0, 10.5):
                th_p, th_m = theta(t, omega, 1), theta(t, omega, -1)
                for sign, gap in ((1, th_p - th_m), (-1, th_m - th_p)):
                    fd = (theta(t + h, omega, sign) - theta(t - h, omega, sign)) / (2 * h)
                    rhs = omega + (LAM / 2) * math.sin(gap)
                    self.assertAlmostEqual(fd, rhs, delta=1e-9)

    def test_integer_gap_identity(self):
        for omega in (-1.1, 0.0, 2.4):
            for n in range(-3, 16):
                gap = theta(n, omega, 1) - theta(n, omega, -1)
                self.assertAlmostEqual((1 - math.cos(gap)) / 2, 2**n / (99 + 2**n), delta=1e-12)

    def test_exact_enumeration_and_first_safe(self):
        self.assertEqual(RS[0], Fraction(1, 100))
        states = [(Fraction(0), ())]
        safe = []
        for n in range(1, 13):
            r = RS[n - 1]
            states = [((x + 2 * r * b) / 3, w + (b,)) for x, w in states for b in (0, 1)]
            if n < 3:
                continue
            ordered = sorted(states)
            self.assertEqual(len(ordered), 2**n)
            self.assertTrue(all(a < b for (a, _), (b, _) in zip(ordered, ordered[1:])))
            self.assertEqual((ordered[0][0], ordered[-1][0]), (0, ONES[n]))
            gap = min(b - a for (a, u), (b, v) in zip(ordered, ordered[1:]) if u[-3:] != v[-3:])
            closed = min((2 * RS[n - j] - ONES[n - j]) / 3**j for j in (1, 2, 3))
            self.assertEqual(gap, closed)
            bound = Fraction(3, 100) * (1 - Fraction(1, 3**n))
            if gap > bound:
                safe.append(n)
            else:
                self.assertLess(gap, bound)
        self.assertEqual(safe, [11, 12])


if __name__ == "__main__":
    unittest.main()
