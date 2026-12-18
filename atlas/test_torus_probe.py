from itertools import product
from random import Random
import unittest
from atlas.torus_probe import joint_distances, persistent_ranks


def probe(points, n):
    return joint_distances([[[1 if (p[j]+x)%n < n//2 else -1 for x in range(n)]
                             for p in points] for j in (0,1)])


class Torus(unittest.TestCase):
    def test_two_loops_vs_torus(self):
        n = 8
        points = list(product(range(n),repeat=2))
        Random(802).shuffle(points)
        for sample,expected in ((points,(1,2,1)),
                                ([p for p in points if 0 in p],(1,2,0)),
                                ([p for p in points if p[0]==p[1]],(1,1,0))):
            self.assertEqual(persistent_ranks(probe(sample,n),.26,.42),expected)

    def test_distinct_scales(self):
        points = list(product(range(8),repeat=2))
        d = probe(points,8)
        self.assertEqual(persistent_ranks(d,.26,.51),(1,2,1))
        self.assertEqual(persistent_ranks(d,.22,.42),(1,0,0))

    def test_corrupted_responses(self):
        points = list(product(range(8),repeat=2))
        rng = Random(47)
        modes = []
        for j in (0,1):
            rows = []
            for point in points:
                row = [1 if (point[j]+x)%8 < 4 else -1 for x in range(256)]
                i = rng.randrange(len(row))
                row[i] *= -1
                rows.append(row)
            modes.append(rows)
        d = joint_distances(modes)
        self.assertEqual(persistent_ranks(d,.28,.45),(1,2,1))
        # At the lower threshold a full class need not be present.
        self.assertEqual(persistent_ranks(d,.24,.45),(1,0,0))

    def test_cycle_filled_at_large_scale(self):
        d = [[min(abs(i-j),4-abs(i-j)) for j in range(4)] for i in range(4)]
        self.assertEqual(persistent_ranks(d,1,1),(1,1,0))
        self.assertEqual(persistent_ranks(d,1,2),(1,0,0))
