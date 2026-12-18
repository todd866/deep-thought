from fractions import Fraction as F
from itertools import product
import unittest

from atlas.quarter_schedule import design, sampling_times, witnesses
from atlas.test_quarter_schedule import brute


class Design(unittest.TestCase):
    def test_against_grid(self):
        for count in range(1, 5):
            for d in (0, F(1, 6), F(1, 4), F(2, 5)):
                for ticks in product(range(6), repeat=count):
                    gaps = tuple(F(t, 3) for t in ticks)
                    schedule, labels = design(sum(gaps), count-1, d)
                    self.assertEqual(sum(schedule), sum(gaps))
                    self.assertGreaterEqual(min(schedule), 0)
                    self.assertEqual(len(schedule), count)
                    self.assertEqual(len(witnesses(schedule, d)), labels)
                    self.assertLessEqual(labels, len(witnesses(gaps, d)))

    def test_independent_pair_enumeration(self):
        # Compare against actual pairs of closed angle histories. This
        # oracle uses neither the reach recurrence nor its witness generator.
        for scale in (2, 3, 4):
            for d in range((scale+1)//2):
                for n in range(1, 4):
                    for ticks in product(range(scale+2), repeat=n):
                        _, labels = design(F(sum(ticks), scale), n-1, F(d, scale))
                        self.assertGreaterEqual(1+brute(ticks, d, scale), labels,
                                                (ticks, d, scale))

    def test_strict_boundary(self):
        d = F(1, 6)
        for n in (2, 3, 5):
            limit = 1+n*(1-2*d)
            self.assertEqual(design(limit-F(1, 10000), n, d)[1], 1)
            self.assertEqual(design(limit, n, d)[1], 2)
            self.assertEqual(design(limit+F(1, 10000), n, d)[1], 2)

    def test_uniform_is_suboptimal(self):
        gaps, count = design(2, 2, F(1, 6))
        self.assertEqual(gaps, (F(5, 7), F(4, 7), F(5, 7)))
        self.assertEqual(count, 1)
        self.assertEqual(brute([4, 4, 4], 1, 6), 1)
        self.assertEqual(brute([30, 24, 30], 7, 42), 0)

    def test_actual_times(self):
        self.assertEqual(sampling_times(2, 2, F(1, 6)),
                         (0, F(5, 14), F(9, 14), 1))
        for s, n, d in product((0, 1, 2, 7), (0, 1, 5), (0, F(49, 100))):
            times = sampling_times(s, n, d)
            self.assertEqual((times[0], times[-1], len(times)), (0, 1, n+2))
            self.assertTrue(all(x < y for x, y in zip(times, times[1:])))
            self.assertEqual(tuple(s*(y-x) for x, y in zip(times, times[1:])),
                             design(s, n, d)[0])

    def test_invalid(self):
        for args in [(-1, 1, 0), (1, -1, 0), (1, 1.5, 0), (0, 0, F(1, 2))]:
            with self.assertRaises(ValueError):
                design(*args)
