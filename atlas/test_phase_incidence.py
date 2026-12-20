"""Check the distribution criterion on every simple graph through four vertices."""
from collections import Counter
from itertools import combinations, product
from unittest import TestCase


def subsets(items):
    for size in range(len(items)+1):
        yield from combinations(items,size)


def component(edges):
    seen = {0}
    for _ in edges:
        for a,b in edges:
            if a in seen or b in seen:
                seen.update((a,b))
    return seen


def states(n,edges,q):
    for g in product(range(q),repeat=len(edges)):
        x = [0]*n
        for (a,b),t in zip(edges,g):
            x[a] += t
            x[b] -= t
        yield tuple(v%q for v in x)


class Incidence(TestCase):
    def check_graph(self,n,edges,q):
        reachable = component(edges)
        base = list(states(n,edges,q))
        for observed in subsets(range(n)):
            def law(z):
                return Counter(tuple((x[i]+(z if i==0 else 0))%q
                                     for i in observed) for x in base)
            initial = law(0)
            for z in range(1,q):
                shifted = law(z)
                if reachable.issubset(observed):
                    self.assertTrue(initial.keys().isdisjoint(shifted))
                    self.assertTrue(all(sum(row[observed.index(i)] for i in reachable)%q == z
                                        for row in shifted))
                else:
                    self.assertEqual(initial,shifted)

    def test_graphs(self):
        for n in range(1,5):
            for edges in subsets(list(combinations(range(n),2))):
                self.check_graph(n,edges,3)

    def test_multigraph(self):
        self.check_graph(5,[(0,0),(1,0),(1,0),(1,2),(4,3)],4)
