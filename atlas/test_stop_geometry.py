"""Exact checks for irregular stopping times and one-bit messages."""
from fractions import Fraction as F
from itertools import combinations
import unittest


def fees(xs):
    return [F(b-a, b+a) for a, b in zip((0,)+xs, xs)]


def rate(xs):
    return sum(fees(xs))


def costs(xs, times):
    total = 0
    for a, b, t in zip((0,)+xs, xs, times):
        total += (b-a)**2/t
        yield total/b**2


class StopGeometry(unittest.TestCase):
    def test_exact_plan(self):
        for n in range(1, 6):
            for xs in combinations(range(1, 10), n):
                r = rate(xs)
                plan = [v/r for v in fees(xs)]
                self.assertEqual(sum(plan), 1)
                self.assertEqual(list(costs(xs, plan)), [r]*n)
                self.assertEqual(rate(tuple(13*x for x in xs)), r)
                for cuts in combinations(range(1, 9), n-1):
                    ts = [F(b-a, 9) for a, b in zip((0,)+cuts, cuts+(9,))]
                    worst = max(costs(xs, ts))
                    self.assertGreaterEqual(worst, r)
                    self.assertEqual(worst == r, ts == plan)

    def test_noncontiguous_bit(self):
        xs = (1, 10, 20, 40, 400)
        results = {}
        for n in range(4):
            for subset in combinations(xs[1:], n):
                first = (1,)+subset
                second = tuple(x for x in xs if x not in first)
                results[first] = max(rate(first), rate(second))
        self.assertEqual(len(results), 15)
        self.assertEqual(min(results[xs[:i]] for i in range(1, 5)), F(71, 33))
        self.assertEqual(min(results.values()), F(800, 401))
        self.assertEqual([s for s, r in results.items() if r == F(800, 401)], [(1, 400)])

    def test_midpoint(self):
        for i, j in combinations(range(1, 9), 2):
            opts = {t: rate((i*i, t, j*j)) for t in range(i*i+1, j*j)}
            self.assertEqual([t for t, r in opts.items() if r == max(opts.values())], [i*j])


if __name__ == '__main__':
    unittest.main()
