"""One adversarial bit substitution, orientation only."""
from itertools import combinations, product
import unittest


def far(a, b):
    return sum(x != y for x, y in zip(a, b[::-1], strict=True)) >= 3


def extend(path, edge):
    return far(edge, edge) and all(far(edge, x) for x in path)


def cycles():
    def walk(start, vertices, path):
        for bit in '01':
            edge = vertices[-1]+bit
            dest = edge[1:]
            if dest < start or not extend(path, edge):
                continue
            if dest == start:
                yield frozenset(path+[edge])
            elif dest not in vertices:
                yield from walk(start, vertices+[dest], path+[edge])

    for bits in product('01', repeat=9):
        start = ''.join(bits)
        yield from walk(start, [start], [])


def orbit(bit):
    word = bit+'1011100010'
    return frozenset((word+word)[i:i+10] for i in range(11))


class Repair(unittest.TestCase):
    def test_nine_impossible(self):
        paths = [[s] for t in product('01', repeat=9)
                 if far(s := ''.join(t), s)]
        for _ in range(9):
            paths = [p+[e] for p in paths for b in '01'
                     if extend(p, e := p[-1][1:]+b)]
        self.assertTrue(paths)
        self.assertFalse(any(extend(p, p[-1][1:]+b) for p in paths for b in '01'))

    def test_only_two_orientations(self):
        forward = frozenset(map(orbit, '01'))
        backward = frozenset(frozenset(e[::-1] for e in c) for c in forward)
        pool = list(cycles())
        self.assertCountEqual(pool, forward | backward)
        pairs = [frozenset((a, b)) for a, b in combinations(pool, 2)
                 if all(far(x, y) for x in a for y in b)]
        self.assertCountEqual(pairs, [forward, backward])

    def test_only_one_branch(self):
        edges = orbit('0') | orbit('1')
        self.assertEqual(len(edges), 21)
        vertices = {e[:-1] for e in edges}
        self.assertEqual({v for v in vertices if {v+'0', v+'1'} <= edges},
                         {'011100010'})
        for bit in '01':
            s = '011100010'+bit+'1011100010'
            self.assertEqual(s[-9:], s[:9])
            self.assertNotIn(s[:9], s[1:-1])
            self.assertEqual({s[i:i+10] for i in range(11)}, orbit(bit))


if __name__ == '__main__':
    unittest.main()
