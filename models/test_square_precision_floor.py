from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from . import square_precision_floor as floor, square_record as game
else:
    import square_precision_floor as floor, square_record as game


class FloorTests(unittest.TestCase):
    def test_event_order_from_projectors(self):
        for i, j in product((1, 2), range(3)):
            pairs = (((0, 2), (1, 3)), ((0, 1), (2, 3)), ((0, 3), (1, 2)))[j]
            counts = [0]*4
            for a, p in game.ROWS[i].items():
                for b, q in game.COLS[j].items():
                    z = floor.event(i, j, a, b)
                    counts[z] += 1
                    for k, (x, y) in enumerate(pairs):
                        # Projectors are scaled by four. Compare the term /64 to ±1/16.
                        self.assertEqual(2*p[x][y]*q[x][y], 4*(z//2 == k)*(-1)**z)
            self.assertEqual(counts, [4]*4)

    def test_schedules(self):
        grid = [F(j, 8) for j in range(-7, 8)] + [F(999999, 1000000)]
        for l, r in product(grid, repeat=2):
            a, b, c = floor.information(l, r, floor.FULL)
            self.assertEqual((a,b,c), (1/(2*(1-l*l)), 0, 1/(2*(1-r*r))))
            self.assertEqual(floor.information(l, r, floor.TERNARY), (a/2, 0, c/2))
            self.assertEqual(floor.information(l, r, floor.BINARY),
                             (a*floor.retained(l), 0, c*floor.retained(r)))
            self.assertGreater(floor.retained(l), F(1, 4))

    def test_boundary_count_all_codes(self):
        for size, limit in enumerate((0, 1, 2, 4), 1):
            best = 0
            for code in product(range(size), repeat=4):
                best = max(best, sum(code.count(z) == 1 for z in code))
            self.assertEqual(best, limit)

    def test_centre_versus_floor(self):
        full = floor.information(0, 0, floor.FULL)[0]
        for code in product(range(2), repeat=4):
            a, _, c = floor.information(0, 0, (code,))
            singleton = int(sum(code) in (1, 3))
            self.assertLessEqual((a+c)/full, 1-F(singleton, 3))
        for n in range(5):
            schedule = floor.MIDDLE*(2*(4-n)) + floor.BINARY*n
            best = F(1, 2)-F(n, 24)
            self.assertEqual(floor.information(0, 0, schedule), (best*full, 0, best*full))

    def test_centre_optimum_can_fail_near_boundary(self):
        for l in (F(0), F(99, 100), F(999999, 1000000)):
            a = floor.information(l, 0, floor.MIDDLE)[0]
            full = floor.information(l, 0, floor.FULL)[0]
            self.assertEqual(a/full, 2*(1-l*l)/(4-l*l))
        self.assertLess(a/full, F(1, 100000))
