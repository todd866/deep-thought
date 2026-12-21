"""Enumerate successors on a bare path with one loop and no phase labels."""
from itertools import product
import unittest


def links(m):
    return {(i, i+1) for i in range(m)} | {(i+1, i) for i in range(m)} | {(m, m)}


def record(xs):
    return list(zip(xs, xs[1:]+xs[:1]))


class FoldOrder(unittest.TestCase):
    def test_all_successors(self):
        for m in range(1, 8):
            arcs = sorted(links(m))
            choices = [[p for p in arcs if p[0] == y] for x, y in arcs]
            total = bijective = full = 0
            for images in product(*choices):
                total += 1
                if len(set(images)) < len(arcs):
                    continue
                bijective += 1
                f = dict(zip(arcs, images))
                p = arcs[0]
                visited = set()
                while p not in visited:
                    visited.add(p)
                    p = f[p]
                if visited != set(arcs):
                    continue
                full += 1
                for p in arcs:
                    self.assertEqual(f[f[p][::-1]], p[::-1])
            self.assertEqual((total, bijective, full), (2**(2*m), 2**m, 1))

    def test_static_edges_from_folds(self):
        for m in range(1, 80):
            n = 2*m+1
            b = m+1
            centre = (b*b) % n
            obs = [min((x-centre) % n, (centre-x) % n) for x in range(n)]
            edges = record(obs)
            self.assertEqual(set(edges), links(m))
            self.assertEqual(len(set(edges)), n)

    def test_assumptions(self):
        arcs = links(2)
        # Immediate reversal is compatible and reversible but fragments the graph.
        self.assertEqual({p[::-1] for p in arcs}, arcs)
        self.assertEqual({(0,1), (1,0)}, {p for p in arcs if 0 in p})
        # Removing the loop still permits all vertex labels to appear.
        self.assertEqual(set(record([0,1,2,1])), arcs-{(2,2)})
        # Extra states allow a different successor after the same visible pair.
        edges = record([0,1,0,1,2,2,1])
        self.assertEqual(set(edges), arcs)
        self.assertEqual({q for p,q in record(edges) if p == (0,1)}, {(1,0),(1,2)})
