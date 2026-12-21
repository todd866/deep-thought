"""Independent checks in graph coordinates, with no modular phase index."""
from itertools import product
import unittest

from atlas.test_fold_order import links


def sectors(f):
    labels = {}
    for start in f:
        if start in labels:
            continue
        x = start
        while x not in labels:
            labels[x] = start
            x = f[x]
        assert x == start
    return labels


class FoldCuts(unittest.TestCase):
    def test_all_permutations(self):
        for m in range(1, 11):
            arcs = sorted(links(m))
            neighbours = [[y for x, y in arcs if x == i] for i in range(m+1)]
            for passes in product((False, True), repeat=m):
                f = {}
                for x, y in arcs:
                    options = neighbours[y]
                    other = y > 0 and passes[y-1]
                    f[x,y] = (y, options[1-options.index(x)] if other else x)
                self.assertEqual(set(f.values()), set(arcs))
                obs = {y for (x,y), (_,z) in f.items() if x != z}
                labels = sectors(f)
                count = len(set(labels.values()))
                self.assertEqual(count == 1, len(obs) == m)
                self.assertEqual(count, 1 + passes.count(False))
                for x, y in arcs:
                    self.assertEqual(labels[x,y], labels[y,x])
                for i in range(1, m+1):
                    a, b = neighbours[i]
                    self.assertEqual(labels[a,i] == labels[b,i], i in obs)

    def test_without_injectivity(self):
        # Both arrivals at the fork take the same exit. A through-passage
        # occurs, but the loop is unreachable from the other two states.
        f = {(0,1): (1,0), (1,0): (0,1), (1,1): (1,0)}
        self.assertEqual(set(f), links(1))
        self.assertTrue(any(x != z for (x,y), (_,z) in f.items() if y == 1))
        self.assertNotIn((1,1), f.values())

    def test_vertex_coverage_misses_blocked_loop(self):
        f = {(0,1): (1,0), (1,0): (0,1), (1,1): (1,1)}
        labels = sectors(f)
        self.assertNotEqual(labels[0,1], labels[1,1])
        self.assertEqual({x for x,y in f if labels[x,y] == labels[0,1]}, {0,1})
