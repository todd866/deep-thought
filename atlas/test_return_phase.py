from collections import deque
from itertools import combinations, product
import math
import unittest

def reachable_phases(n, edges, mod, base=0):
    adj = [[] for _ in range(n)]
    for u, v, w in edges:
        adj[u].append((v, w % mod))
        adj[v].append((u, (-w) % mod))
    seen, q = {(base, 0)}, deque([(base, 0)])
    while q:
        u, p = q.popleft()
        for v, w in adj[u]:
            nxt = (v, (p + w) % mod)
            if nxt not in seen:
                seen.add(nxt)
                q.append(nxt)
    return [{p for u, p in seen if u == v} for v in range(n)]

def cycle_gcd(n, edges, mod, base=0):
    adj = [[] for _ in range(n)]
    for i, (u, v, w) in enumerate(edges):
        adj[u].append((v, w, i))
        adj[v].append((u, -w, i))
    pot, tree, q = {base: 0}, set(), deque([base])
    while q:
        u = q.popleft()
        for v, w, i in adj[u]:
            if v not in pot:
                pot[v] = pot[u] + w
                tree.add(i)
                q.append(v)
    assert len(pot) == n
    sums = [pot[u] + w - pot[v] for i, (u, v, w) in enumerate(edges) if i not in tree]
    return math.gcd(mod, *sums)

class TestPhaseReachability(unittest.TestCase):
    def test_k4_all_labellings_mod_2_to_4(self):
        pairs = list(combinations(range(4), 2))
        for mod in range(2, 5):
            for ws in product(range(mod), repeat=len(pairs)):
                edges = [(u, v, w) for (u, v), w in zip(pairs, ws)]
                g = cycle_gcd(4, edges, mod)
                phases = reachable_phases(4, edges, mod)
                self.assertEqual([len(ps) for ps in phases], [mod // g] * 4)

    def test_ring_and_cut(self):
        ring = [(0, 1, 1), (1, 2, 1), (2, 0, 1)]
        self.assertEqual(reachable_phases(3, ring, 12),
                         [set(range(i, 12, 3)) for i in range(3)])
        self.assertEqual(reachable_phases(3, ring[:-1], 12), [{0}, {1}, {2}])
        self.assertEqual(reachable_phases(3, ring, 5), [set(range(5))] * 3)

    def test_tree_allows_endpoint_phase_readout(self):
        edges = [(0, 1, 2), (1, 2, 5), (1, 3, 3)]
        self.assertEqual(cycle_gcd(4, edges, 6), 6)
        self.assertEqual(reachable_phases(4, edges, 6), [{0}, {2}, {1}, {5}])

    def test_nonzero_circulation_triangle_obstructs_readout(self):
        for mod, c in ((5, 1), (6, 2), (6, 3)):
            edges = [(0, 1, 1), (1, 2, 1), (2, 0, (c - 2) % mod)]
            g = cycle_gcd(3, edges, mod)
            phases = reachable_phases(3, edges, mod)
            self.assertGreater(mod // g, 1)
            self.assertEqual([len(ps) for ps in phases], [mod // g] * 3)

if __name__ == "__main__":
    unittest.main()
