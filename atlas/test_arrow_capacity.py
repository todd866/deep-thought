"""Exhaustive six-bit support certificate, standard library only."""
from fractions import Fraction
from itertools import combinations, product
import unittest


def cycles():
    def extend(start, path, used):
        for bit in '01':
            edge = path[-1] + bit
            if edge[::-1] == edge or edge[::-1] in used:
                continue
            dest = edge[1:]
            if dest == start:
                yield used | {edge}
            elif dest > start and dest not in path:
                yield from extend(start, path + [dest], used | {edge})

    for bits in product('01', repeat=5):
        start = ''.join(bits)
        yield from extend(start, [start], frozenset())


def compatible(a, b):
    return all(e[::-1] not in b for e in a)


def maximal(pool, chosen=(), support=frozenset()):
    # Try each possible next cycle in index order. Check maximality
    # against the full catalogue, including skipped earlier indices.
    for i in range(chosen[-1]+1 if chosen else 0, len(pool)):
        if compatible(pool[i], support):
            yield from maximal(pool, chosen+(i,), support | pool[i])
    if all(i in chosen or not compatible(c, support) for i, c in enumerate(pool)):
        yield [pool[i] for i in chosen]


class Capacity(unittest.TestCase):
    def test_catalogue(self):
        pool = list(cycles())
        self.assertEqual(len(pool), len(set(pool)))
        self.assertEqual((len(pool), min(map(len, pool))), (20, 6))
        self.assertEqual(sorted(map(len, maximal(pool))), [3]*16 + [8]*2)

    def test_sparse_determinants(self):
        for group in maximal(list(cycles())):
            if len(group) != 3:
                continue
            vertices = [{e[:5] for e in c} for c in group]
            self.assertTrue(any(a & b for a, b in combinations(vertices, 2)))
            self.assertLess(sum(Fraction(77, 100)**len(c) for c in group), 1)

    def test_dense_returns(self):
        routes = {a+b+'011'+c+'010' for a, b, c in
                  product(('', '10'), ('', '0'), ('', '1'))}
        def trace(w):
            s = '11010'+w
            self.assertEqual(s[-5:], '11010')
            self.assertNotIn('11010', s[1:-1])
            return frozenset(s[i:i+6] for i in range(len(w)))

        forward = frozenset(map(trace, routes))
        backward = frozenset(frozenset(e[::-1] for e in c) for c in forward)
        dense = [frozenset(g) for g in maximal(list(cycles())) if len(g) == 8]
        self.assertCountEqual(dense, [forward, backward])


if __name__ == '__main__':
    unittest.main()
