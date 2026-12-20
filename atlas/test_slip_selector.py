from collections import Counter
from itertools import product
from unittest import TestCase

from atlas.selector_audit import collision


class SelectorAudit(TestCase):
    def test_all_small_relations(self):
        options = [tuple(i for i in range(3) if mask >> i & 1) for mask in range(1, 8)]
        for rows in product(options, repeat=4):
            tables = list(product(*rows))
            witness = collision(rows)
            self.assertEqual(witness is None, len(set(map(sorted_tuple, tables))) == len(tables))
            if witness:
                a, b = witness
                self.assertIn(a, tables)
                self.assertIn(b, tables)
                self.assertNotEqual(a, b)
                self.assertEqual(Counter(a), Counter(b))

    def test_invalid_and_repeated(self):
        with self.assertRaises(ValueError):
            collision([[1], []])
        self.assertIsNone(collision([]))
        self.assertIsNone(collision([['x', 'x'], ['x', None]]))

    def test_pinned_example(self):
        anchors = [(0,4),(1,1),(1,3),(2,0),(3,2),(3,4),(4,1),(4,2)]
        cells = list(product(range(5), repeat=2))
        rows = [[i for i,(a,b) in enumerate(anchors)
                 if (x-a)%5 < 2 and (y-b)%5 < 2] for x,y in cells]
        base = [0,6,6,7,0, 0,1,1,2,0, 3,1,1,2,2, 3,3,4,4,5, 5,6,4,7,5]
        matches = [v for v in product(*rows) if Counter(v) == Counter(base)]
        self.assertEqual(len(matches), 3)
        self.assertEqual({v[22] for v in matches}, {4,6,7})
        self.assertEqual([cells[i] for i in range(25) if len({v[i] for v in matches}) > 1],
                         [(0,2),(4,2),(4,3)])


def sorted_tuple(v):
    return tuple(sorted(v))
