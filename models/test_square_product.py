"""Exhaustive checks for composing optimal row games."""
from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from .square_product import KINDS, KEYS, local, early_targets, outcomes, vertices
else:
    from square_product import KINDS, KEYS, local, early_targets, outcomes, vertices

ROWS = tuple(product(range(3),repeat=2))


def components(vs,radius):
    remaining = set(vs)
    sizes = []
    while remaining:
        todo = [remaining.pop()]
        size = 0
        while todo:
            x = todo.pop()
            size += 1
            adjacent = {y for y in remaining if sum(a!=b for a,b in zip(x,y))<=radius}
            remaining -= adjacent
            todo.extend(adjacent)
        sizes.append(size)
    return sorted(sizes)


class ProductTests(unittest.TestCase):
    def test_blocks(self):
        for t,x,w in product(KINDS,ROWS,KEYS):
            support = dict(local(t,x,w))
            self.assertEqual(sum(support.values()),1)
            self.assertEqual(set(support.values()),{F(1,len(support))})
            for k in support:
                self.assertTrue(all(i!=target for i,target in zip(x,early_targets(t,k,w))))
        for t,x,k in product(KINDS,ROWS,KEYS):
            self.assertEqual(sum(dict(local(t,x,w)).get(k,0) for w in KEYS),1)

    def test_every_two_block_context(self):
        for kinds,words in product(product(KINDS,repeat=2),product(KEYS,repeat=2)):
            risky = vertices(kinds,words)
            self.assertEqual(len(risky),16)
            for rows in product(ROWS,repeat=2):
                hits = F(0)
                for r in range(3):
                    bits = [F(0),F(0)]
                    for c,target,p in outcomes(kinds,rows,words,r):
                        bits[c] += p
                        if target==r:
                            hits += p
                    self.assertEqual(bits,[F(1,2)]*2)
                self.assertEqual(hits/9,F(1,9) if sum(rows,()) in risky else 0)

    def test_component_sizes(self):
        for kinds in product(KINDS,repeat=3):
            vs = vertices(kinds,((0,1),(1,1),(1,0)))
            self.assertEqual(len(vs),64)
            sizes = [1]
            for t in kinds:
                sizes = [s*r for s in sizes for r in ((1,3) if t=="split" else (4,))]
            self.assertEqual(components(vs,1),sorted(sizes))
            self.assertEqual(components(vs,2),[64])
