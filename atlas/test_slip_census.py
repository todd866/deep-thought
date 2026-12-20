"""All eight-box subsets of the 25 adjacent cyclic boxes."""
from collections import Counter
from itertools import combinations, product
from unittest import TestCase

from atlas.selector_audit import collision


class Census(TestCase):
    def test_full_grid(self):
        boxes = [sum(1 << (5*((x+i)%5)+(y+j)%5) for i,j in product(range(2), repeat=2))
                 for x,y in product(range(5), repeat=2)]
        self.assertEqual(len(set(boxes)), 25)
        maxima = Counter()
        for cover in combinations(boxes, 8):
            a,b,c,d,e,f,g,h = cover
            if a|b|c|d|e|f|g|h != (1 << 25)-1:
                continue
            rows = [[i for i,box in enumerate(cover) if box & (1 << cell)]
                    for cell in range(25)]
            histograms = Counter(tuple(sorted(rule)) for rule in product(*rows))
            largest = max(histograms.values())
            maxima[largest] += 1
            witness = collision(rows)
            self.assertEqual(witness is None, largest == 1)
            if witness:
                left, right = witness
                self.assertNotEqual(left, right)
                self.assertEqual(Counter(left), Counter(right))
                for table in witness:
                    self.assertEqual(len(table), len(rows))
                    self.assertTrue(all(v in row for v,row in zip(table,rows)))
        self.assertEqual(maxima, {1: 100, 2: 200, 3: 100})
