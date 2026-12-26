"""Exact integer comparison of hidden-phase sums and visible interactions."""
from itertools import product
from math import prod
import unittest


def subsets(n):
    return [tuple(i for i in range(n) if m >> i & 1) for m in range(1 << n)]


class NetworkClosure(unittest.TestCase):
    def check_network(self, edges, numerators):
        # Bias r_i = numerator / 4. The integer scale is common to every view.
        n = 1 + max(max(e) for e in edges)
        phases = [tuple(prod(s[v] for v in e) for e in edges)
                  for s in product((-1, 1), repeat=n)]
        views = subsets(len(edges))
        visible = list(product((-1, 1), repeat=len(edges)))
        closures = {t for t in views if t and all(numerators[i] for i in t)
                    and all(sum(v in edges[i] for i in t) % 2 == 0 for v in range(n))}
        laws = {}
        for a in views:
            active = {t for t in closures if set(t) <= set(a)}
            law = []
            for x in visible:
                direct = sum(prod(4 + x[i]*numerators[i]*s[i] for i in a) for s in phases)
                terms = sum(4**(len(a)-len(t))*prod(x[i]*numerators[i] for i in t)
                            for t in active)
                self.assertEqual(direct, (4**len(a)+terms)*len(phases))
                law.append(direct * 4**(len(edges)-len(a)))
            self.assertEqual(len(set(law)) > 1, bool(active))
            self.assertEqual(law[visible.index(tuple(-1 if v < 0 else 1 for v in numerators))],
                             max(law))
            for b, old in laws.items():
                if set(b) <= set(a):
                    self.assertEqual(old != law, any(set(t)-set(b) for t in active))
            laws[a] = law
        return closures

    def test_shared_diagonal_and_bridge(self):
        edges = [(0,1), (1,2), (2,3), (3,0), (3,4), (0,2)]
        self.assertEqual(self.check_network(edges, [1,2,-1,3,2,-3]),
                         {(0,1,2,3), (0,1,5), (2,3,5)})

    def test_hyperedges(self):
        edges = [(0,1,2), (0,1,3), (2,3), (0,1,2)]
        self.assertEqual(self.check_network(edges, [1,-2,3,0]), {(0,1,2)})
        self.assertEqual(self.check_network(edges, [1,-2,0,2]), {(0,3)})


if __name__ == "__main__":
    unittest.main()
