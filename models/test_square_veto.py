"""Integer matrices with a common omitted denominator for each pure-state pair."""
from collections import Counter
from itertools import product
import unittest


def marginal(state, group):
    def select(word, keep):
        return tuple(x for i, x in enumerate(word) if bool(group & (1 << i)) == keep)
    result = Counter()
    for x, y in product(state, repeat=2):
        if select(x, False) == select(y, False):
            result[select(x, True), select(y, True)] += state[x]*state[y]
    return result


class VetoTest(unittest.TestCase):
    def check_labels(self, p, q, zero_triples):
        norm = sum(x*x for x in p.values())
        self.assertEqual(sum(y*y for y in q.values()), norm)
        for group in range(16):
            a, b = marginal(p, group), marginal(q, group)
            self.assertEqual(sum(a[x, y] for x, y in a if x == y), norm)
            loses = group.bit_count() <= 2 or group in zero_triples
            self.assertEqual(a == b, loses)
            self.assertEqual(sum(a[x, y]*b[y, x] for x, y in a) == 0, not loses)

    def test_edges(self):
        p = {(a, b, c, d): (-1)**(a*b+a*d+b*c)
             for a, b, c, d in product(range(2), repeat=4)}
        q = {x: sign*(-1)**(x[0]+x[1]) for x, sign in p.items()}
        self.check_labels(p, q, set())

    def test_single_face(self):
        p = {(a, x, (x+a) % 3, (x+2*a) % 3): 1
             for a, x in product(range(2), range(3))}
        self.check_labels(p, {x: (-1)**x[0] for x in p}, {14})

    def test_hollow(self):
        p = {(i,)*4: 1 for i in range(2)}
        self.check_labels(p, {x: (-1)**x[0] for x in p}, {7, 11, 13, 14})
