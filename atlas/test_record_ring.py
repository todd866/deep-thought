"""Independent orbit counts from exact integer multiplicities."""
from collections import Counter
from itertools import combinations, product
from math import gcd
import unittest


def counts(n, edges, m):
    law = Counter({(0,)*n:1})
    for i,j in edges:
        nxt = Counter()
        for x,weight in law.items():
            for g in range(m):
                y = list(x)
                y[i] = (y[i]+g) % m
                y[j] = (y[j]+g) % m
                nxt[tuple(y)] += weight
        law = nxt
    return law


class RecordRing(unittest.TestCase):
    def test_all_connected_four_site_graphs(self):
        cases = 0
        for mask in range(64):
            edges = [e for j,e in enumerate(combinations(range(4),2)) if mask >> j & 1]
            seen = {0}
            for _ in range(4):
                for e in edges:
                    if seen.intersection(e):
                        seen.update(e)
            if len(seen) != 4:
                continue
            cases += 1
            signs = next((s for s in product((-1,1),repeat=4)
                          if all(s[i]!=s[j] for i,j in edges)),None)
            for m in range(2,7):
                law = counts(4, edges, m)
                self.assertEqual(law,counts(4,edges[::-1],m))
                self.assertEqual(len(set(law.values())),1)
                self.assertEqual(sum(law.values()),m**len(edges))
                if signs:
                    allowed = lambda x: sum(a*b for a,b in zip(x,signs)) % m == 0
                else:
                    allowed = lambda x: sum(x) % gcd(2,m) == 0
                self.assertEqual(set(law),{x for x in product(range(m),repeat=4) if allowed(x)})
        self.assertEqual(cases,38)

    def test_one_extra_contact(self):
        square = [(0,1),(1,2),(2,3),(3,0)]
        for m in (3,4,5,6,8):
            before = counts(4,square,m)
            control = counts(4,square+[(0,1)],m)
            after = counts(4,square+[(0,2)],m)
            self.assertEqual(set(control),set(before))
            self.assertEqual(m**4//len(before),m)
            self.assertEqual(m**4//len(after),gcd(2,m))
