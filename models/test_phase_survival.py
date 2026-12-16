"""Exact small-grid checks of branch constancy and surviving slice widths."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from .phase_survival import impulse, run_bound, trace, lift
else:
    from phase_survival import impulse, run_bound, trace, lift


class SurvivalTests(unittest.TestCase):
    def test_run(self):
        self.assertEqual(run_bound(4, 20, F(1, 8)), F(1, 5265664))
        self.assertEqual(run_bound(4, 20, F(1, 8), 1000), F(1000, 5265664))
        self.assertEqual(run_bound(4, 3, F(1, 8)), F(1, 64))
        self.assertEqual(run_bound(4, 3, F(1, 8), 100), 1)
        for k in range(2, 10):
            for j in range(30):
                self.assertGreaterEqual(impulse(k, j), 2**(j//2))

    def test_finite_slices(self):
        # A grid has atoms. Check the diameter inequality, not a Haar probability.
        for k in range(2, 6):
            b = F(2, 9)
            slices = defaultdict(list)
            for seed in product([F(i, 9) for i in range(-2, 3)], repeat=k):
                xs = trace(seed, k+6)
                shifts = set()
                for t in range(7):
                    if abs(xs[k-1+t]) > b:
                        break
                    if t:
                        shifts.add(xs[k-1+t]-sum(xs[t-1:t+k-1]))
                        self.assertEqual(len(shifts), 1)
                    slices[seed[:-1], t].append(seed[-1])
            for (_, t), ys in slices.items():
                self.assertLessEqual((max(ys)-min(ys))*impulse(k, t), 2*b)

    def test_clock_to_closure(self):
        for k in range(2, 8):
            x = [F(2*j+1, 47) for j in range(k)]
            for _ in range(50):
                x.append((sum(x[-k:])+F(7, 31))%1)
            ds = tuple(lift(x[i]-(k+1)*x[i+k]+k*x[i+k+1]) for i in range(48))
            self.assertEqual(trace(ds[:k], len(ds)), ds)

    def test_exceptions(self):
        cycle = (F(1, 4), -F(1, 4), -F(1, 4), -F(1, 4))
        self.assertEqual(trace(cycle[:3], 24), cycle*6)
        with self.assertRaises(ValueError):
            run_bound(3, 24, F(1, 4))
        self.assertEqual(trace([F(1, 5)]*6, 40), (F(1, 5),)*40)

    def test_energy(self):
        for k in (3, 4, 6):
            x = trace([F(1, 10**9)]*k, k+17)
            def energy(i):
                return sum(t*t for t in x[i:i+k])-x[i+k]**2
            self.assertEqual(energy(0)-energy(16),
                             2*sum((x[k+j+1]-x[k+j])**2 for j in range(16)))
