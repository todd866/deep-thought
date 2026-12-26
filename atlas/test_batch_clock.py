"""Exact arithmetic controls for the batch clock."""
from fractions import Fraction
from itertools import product
import unittest


def inspect_walk(walk):
    edges = list(zip(walk, walk[1:] + walk[:1]))
    changes = [((x & ~y).bit_count(), (y & ~x).bit_count()) for x, y in edges]
    return (sum(d == 0 and a > 0 for d, a in changes),
            sum(d*d for d, _ in changes), changes)


class BatchClock(unittest.TestCase):
    def test_reward_sweep(self):
        # Gemini's independent threshold check, including capacity saturation.
        b = 6
        ties = {k*k+3*k+1: {k, k+1} for k in range(b)}
        for r in range(46):
            pay = [Fraction(r*d-d*d, d+1) for d in range(b+1)]
            sizes = {d for d, v in enumerate(pay) if v == max(pay)}
            if r in ties:
                self.assertEqual(sizes, ties[r])
            else:
                self.assertEqual(sizes, {sum(t < r for t in ties)})

    def test_all_walks(self):
        for b in (1, 2, 3):
            cases = []
            for r in (0, 1, 2, 5, 6, 8, 11, 12, 15):
                pay = [Fraction(r*d-d*d, d+1) for d in range(b+1)]
                q = max(pay)
                cases.append((r, q, {i for i, x in enumerate(pay) if x == q}))
            for m in range(1, 6):
                for walk in product(range(2**b), repeat=m):
                    g, cost, changes = inspect_walk(walk)
                    for r, q, sizes in cases:
                        gap = m*q.numerator - (r*g-cost)*q.denominator
                        self.assertGreaterEqual(gap, 0)
                        self.assertEqual(gap == 0, all(
                            (d, a) == (0, 1) or (a == 0 and d in sizes)
                            for d, a in changes))
                        if gap == 0 and len(sizes) == 1:
                            period = 1 + min(sizes)
                            self.assertEqual(m % period, 0)
                            for i, x in enumerate(walk):
                                self.assertEqual((x.bit_count()-walk[0].bit_count()-i) % period, 0)

    def test_spare_capacity(self):
        for walk in [(0, 1, 3, 0, 1, 3), (0, 1, 3, 7, 15, 3)]:
            g, cost, _ = inspect_walk(walk)
            self.assertEqual(8*g-cost, 4*len(walk))
            self.assertEqual([x.bit_count() % 3 for x in walk], [0, 1, 2]*2)

    def test_tie(self):
        for k in range(8):
            for d in (k, k+1):
                walk = tuple((1 << i)-1 for i in range(d+1))
                g, cost, _ = inspect_walk(walk)
                self.assertEqual((k*k+3*k+1)*g-cost, len(walk)*k*(k+1))


if __name__ == "__main__":
    unittest.main()
