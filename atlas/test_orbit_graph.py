"""Unlabelled orbit-graph recovery and finite-projection reflection checks."""
from collections import deque
import unittest


def snapshot(t, k, indices):
    return tuple(((1 + i % 2) * t + k) % (2 * i + 3) for i in indices)


def shift(state, indices, sign, extra):
    return tuple((x + sign * (1 + i % 2 + extra)) % (2 * i + 3)
                 for x, i in zip(state, indices))


def build_graph(nodes, indices):
    node_set = set(nodes)
    return {
        v: {u for s in (1, -1) for e in (0, 1)
            if (u := shift(v, indices, s, e)) in node_set}
        for v in node_set
    }


def bfs_distances(adj, start):
    dist, queue = {start: 0}, deque([start])
    while queue:
        v = queue.popleft()
        for u in adj[v]:
            if u not in dist:
                dist[u] = dist[v] + 1
                queue.append(u)
    return dist


def reachable_projection(indices):
    zero = (0,) * len(indices)
    seen, queue = {zero}, deque([zero])
    while queue:
        v = queue.popleft()
        for extra in (0, 1):
            u = shift(v, indices, 1, extra)
            if u not in seen:
                seen.add(u)
                queue.append(u)
    return seen


def reflect(x, y, z, indices):
    return tuple((a + b - c) % (2 * i + 3) for a, b, c, i in zip(x, y, z, indices))


class OrbitGraphTest(unittest.TestCase):
    def test_origin_ages_and_outward_moves(self):
        cases = [(T, tuple(range(2 * T + 2))) for T in (2, 3, 8, 20)]
        cases.append((60, (120, 121)))
        for T, indices in cases:
            states = {(t, k): snapshot(t, k, indices)
                      for t in range(T + 1) for k in range(t + 1)}
            self.assertEqual(len(set(states.values())), (T + 1) * (T + 2) // 2)
            adj = build_graph(states.values(), indices)
            for v, nbrs in adj.items():
                self.assertNotIn(v, nbrs)
                self.assertTrue(all(v in adj[u] for u in nbrs))

            frontier = {states[(T, k)] for k in range(T + 1)}
            origins = [v for v in adj if v not in frontier and len(adj[v]) == 2]
            self.assertEqual(origins, [states[(0, 0)]])

            dist = bfs_distances(adj, origins[0])
            self.assertEqual(len(dist), len(adj))
            for (t, k), v in states.items():
                self.assertEqual(dist[v], t)
                self.assertTrue(all(abs(dist[u] - t) == 1 for u in adj[v]))
                if t < T:
                    self.assertEqual(len(adj[v]), 2 if t == 0 else 3 if k in (0, t) else 4)
                outward = {u for u in adj[v] if dist[u] == t + 1}
                expected = {states[(t + 1, k)], states[(t + 1, k + 1)]} if t < T else set()
                self.assertEqual(outward, expected)

    def test_finite_projection_reflection(self):
        for indices in ((0,), (1,), (0, 1), (0, 6), (1, 6), (0, 1, 2), (0, 3, 6)):
            nodes = sorted(reachable_projection(indices))
            adj = build_graph(nodes, indices)
            self.assertEqual(len({len(nbrs) for nbrs in adj.values()}), 1)
            zero = (0,) * len(indices)
            self.assertIn(snapshot(37, 19, indices), adj)
            picks = nodes[::max(1, len(nodes) // 5)][:6]
            pairs = [(zero, y) for y in picks] + list(zip(picks, reversed(picks)))
            for x, y in pairs:
                image = {z: reflect(x, y, z, indices) for z in adj}
                self.assertEqual((image[x], image[y]), (y, x))
                self.assertEqual(set(image.values()), set(adj))
                for z, nbrs in adj.items():
                    self.assertEqual(image[image[z]], z)
                    self.assertEqual({image[w] for w in nbrs}, adj[image[z]])

    def test_apparent_predecessor(self):
        from math import lcm
        for window in ((0, 1), (1, 4, 6), (0, 10, 20, 51), tuple(range(60))):
            zero = (0,)*len(window)
            m = lcm(*(2*i+3 for i in window))
            for age in (m, 11*m, 1000*m):
                self.assertEqual(snapshot(age-1, 0, window), shift(zero, window, -1, 0))
                self.assertEqual(snapshot(age, 0, window), zero)
                self.assertNotEqual(snapshot(age, 0, (2*age,)), (0,))
