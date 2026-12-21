"""Directed edge port tour on mirrored branch trees."""
from unittest import TestCase

from atlas.test_branch_store import edges


def _cyclic(neigh, u, d):
    i = neigh.index(u)
    return neigh[(i + d) % len(neigh)]


def advance(e, graph):
    u, v = e
    return (v, _cyclic(graph[v], u, 1))


def retreat(e, graph):
    v, w = e
    return (_cyclic(graph[v], w, -1), v)


def port_sign(e):
    u, _ = e
    return u[0] if u else 0


def vertex_sign(v):
    return v[0] if len(v) >= 2 else 0


class PortTour(TestCase):
    def _run(self, b, depth, entrance):
        graph = edges(b, depth)
        M = (b**depth - 1) // (b - 1)
        e0 = ((), entrance)
        seen, e = set(), e0
        for i in range(4*M):
            self.assertNotIn(e, seen)
            seen.add(e)
            if i % (2*M) == 0:
                self.assertEqual(e, ((), entrance if i == 0 else (-entrance[0],)))
                self.assertEqual(port_sign(e), 0)
            else:
                self.assertEqual(port_sign(e), entrance[0] if i < 2*M else -entrance[0])
            nxt = advance(e, graph)
            self.assertEqual(retreat(nxt, graph), e)
            e = nxt
        self.assertEqual(e, e0)
        self.assertEqual(len(seen), sum(map(len, graph.values())))

    def test_cycle_and_signs(self):
        for b in (2, 3):
            for depth in range(1, 6):
                for entrance in ((1,), (-1,)):
                    self._run(b, depth, entrance)

    def test_binary_depth12(self):
        for entrance in ((1,), (-1,)):
            self._run(2, 12, entrance)

    def test_vertex_display_control(self):
        graph = edges(2, 3)
        e = ((), (1,))
        for _ in range(6):
            e = advance(e, graph)
        self.assertEqual(e, ((1, 0), (1,)))
        self.assertEqual(port_sign(e), 1)
        self.assertEqual(vertex_sign(e[1]), 0)

    def test_spare_bound_attained(self):
        # Each disjoint cycle has m blocks followed by exactly one spare.
        for m, spares, width in ((7, 1, 4), (5, 3, 2), (12, 4, 8)):
            period = m*width + 1
            starts = {(cycle, a*width) for cycle in range(spares) for a in range(m)}
            for k in range(m+1):
                bad = {(cycle, x) for cycle, x in starts if any(
                    (cycle, (x+j*width) % period) not in starts for j in range(1, k+1))}
                self.assertEqual(len(bad), k*spares)
