import unittest
from fractions import Fraction as Q
from itertools import product


class BlindRigidity(unittest.TestCase):
    def test_all_colourings(self):
        for n in range(1, 4):
            cube = range(2**n)
            solutions = [f for f in product((0, 1), repeat=len(cube))
                         if all(f[x] != f[x ^ (1 << i)] for x in cube for i in range(n))]
            self.assertEqual(solutions, [tuple((x.bit_count() + b) % 2 for x in cube)
                                         for b in (0, 1)])

    def test_weighted_edges(self):
        for a, b, i, j in product(range(2), range(2), range(6), range(6)):
            u, v = Q(i, 10), Q(j, 10)
            kept = u + v if a == b else 0
            visible = abs((-1)**a * u + (-1)**b * v)
            self.assertLessEqual(kept, visible)
            self.assertEqual(visible - kept, 0 if a == b else abs(u - v))

    def test_sharp(self):
        for i in range(21):
            t = Q(i, 20)
            kept = 0
            laws = [[0] * 4 for _ in range(2)]
            for x, flag, ref in product(range(2), repeat=3):
                mass = (t if flag else 1 - t) / 4
                label = ref if flag else ref ^ x
                after = ref if flag else ref ^ (1 - x)
                kept += mass * (label == after)
                laws[label][2 * flag + ref] += 2 * mass
            self.assertEqual(list(map(sum, laws)), [1, 1])
            self.assertEqual(kept, t)
            self.assertEqual(sum(abs(a-b) for a, b in zip(*laws)) / 2, t)
