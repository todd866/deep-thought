"""Angles in thirds of a turn. Costs multiplied by nine."""
from itertools import product
import unittest


def costs(turns, a, b):
    return [a*x*x+b*(x-2*y)**2 for x, y in zip(turns, turns[1:])]


class SlipDrag(unittest.TestCase):
    def test_all_lifts_short_ring(self):
        # A single phase excursion of 10 thirds costs more than the
        # optimum on this six-site ring for the coefficients below.
        for a, b in [(1, 1), (29, 10), (3, 1), (31, 10), (6, 1)]:
            goal = min(6*(a+9*b), 3*(5*a+9*b))
            self.assertGreater(a*10**2, goal)
            best, count = None, 0
            for raw in product(range(-8, 10, 3), repeat=6):
                t = [v*(-1)**i for i, v in enumerate(raw)]
                value = sum(costs(t+t[:1], a, b))
                if best is None or value < best:
                    best, count = value, 1
                elif best == value:
                    count += 1
            self.assertEqual(best, goal)
            self.assertEqual(count, 18 if a == 3*b else (2 if a < 3*b else 1))

    def test_readout(self):
        for bits in product((0, 1), repeat=10):
            route = [r for bit in bits for r in (-2 if bit else 1, -1)]+[1]
            self.assertEqual(costs(route, 3, 1), [12]*20)
            links = [(x-2*y)//3 for x, y in zip(route, route[1:])]
            self.assertEqual(tuple(int(w % 2 == 0) for w in links[::2]), bits)
            self.assertTrue(all((v-(-1)**i) % 3 == 0 for i, v in enumerate(route)))
