"""Integer matrix checks for equal access with different parity costs."""
from collections import Counter
from itertools import product
import unittest

ORDER = ((0, 0), (1, 1), (1, 0), (0, 1))
AXES = tuple(product("XYZ", repeat=2))


def label(example, sign):
    a, b, x, y, z = [(2, 2, 4, 1, 0), (4, 0, 2, 1, 2), (2, 2, 2, 1, 2)][example]
    rows = [[10, a, x, y], [a, 10, y, z], [x, y, 10, b], [y, z, b, 10]]
    def word(i):
        d = (i // 2) ^ sign
        return ORDER[i] + (d, d)
    return {(word(i), word(j)): rows[i][j]*(-1)**(sign*((i//2) ^ (j//2)))
            for i, j in product(range(4), repeat=2)}


def reduce_to(matrix, mask):
    def keep(x, m):
        return tuple(t for i, t in enumerate(x) if (m >> i) & 1)
    result = Counter()
    for (x, y), c in matrix.items():
        if keep(x, 15 ^ mask) == keep(y, 15 ^ mask):
            result[keep(x, mask), keep(y, mask)] += c
    return result


def commutator(matrix, axes):
    def act(word):
        a, b = word[:2]
        x, y = axes
        phase = (1j)**axes.count('Y') * (-1)**(a*(x != 'X')+b*(y != 'X'))
        return (a ^ (x != 'Z'), b ^ (y != 'Z'), *word[2:]), phase
    out = Counter()
    for (i, j), value in matrix.items():
        u, p = act(i)
        v, q = act(j)
        out[u, j] += p*value
        out[i, v] -= q.conjugate()*value
    return out


class Basis(unittest.TestCase):
    def test_all_groups(self):
        for ex in (0, 1, 2):
            p, q = [label(ex, s) for s in (0, 1)]
            for state in (p, q):
                self.assertEqual(sum(v for (x, y), v in state.items() if x == y), 40)
                self.assertEqual(sum(v*v for v in state.values()), 436 if ex == 2 else 452)
                for i, j in state:
                    self.assertEqual(state[i, j], state[j, i])
                    self.assertGreater(state[i, i], sum(abs(v) for (x, y), v in state.items()
                                                       if x == i and x != y))
            for mask in range(16):
                left, right = reduce_to(p, mask), reduce_to(q, mask)
                if mask.bit_count() <= 2:
                    self.assertEqual(left, right)
                elif mask in (7, 11, 15):
                    self.assertEqual(sum(left[k]*right[k] for k in left), 0)
                else:
                    delta = {k: left[k]-right[k] for k in left.keys() | right.keys()
                             if left[k] != right[k]}
                    self.assertEqual(len(delta), 4)
                    for (i, j), value in delta.items():
                        self.assertEqual(j, tuple(1-t for t in i))
                        self.assertEqual(value, 4 if mask == 13 else 2)

    def test_gram(self):
        for sign in (0, 1):
            cols = [commutator(label(0, sign), axis) for axis in AXES]
            diagonal = [64, 144, 904, 128, 80, 904, 904, 904, 144]
            for i, j in product(range(9), repeat=2):
                dot = sum(v.conjugate()*cols[j][k] for k, v in cols[i].items()).real
                expected = {(4, 8): -64, (5, 7): 352}.get(tuple(sorted((i, j))), 0)
                self.assertEqual(dot, diagonal[i] if i == j else expected)
            self.assertFalse(any(commutator(label(1, sign), ('X', 'X')).values()))

    def test_optimal_dephasing(self):
        def flip(word):
            return (1-word[0], 1-word[1], *word[2:])
        for sign in (0, 1):
            before = label(0, sign)
            after = label(2, sign)
            for (i, j), value in before.items():
                self.assertEqual(value + before[flip(i), flip(j)], 2*after[i, j])
