"""Exact signed-projector checks and exhaustive information comparisons."""
from fractions import Fraction as F
from itertools import combinations, product
import unittest

if __package__:
    from . import square_bit as bit, square_record as game, square_replies as scan
else:
    import square_bit as bit, square_record as game, square_replies as scan


def rates(edge, value, phases):
    x, y = edge
    a, b = phases[x]
    c, d = phases[y]
    cross = (a*c+b*d)*value[0] - (a*d-b*c)*value[1]
    result = {}
    for i, j in product((1, 2), range(3)):
        result[i, j] = 0
        for u, p in game.ROWS[i].items():
            for v, q in game.COLS[j].items():
                prob = F(sum(p[k][k]*q[k][k] for k in range(4))
                         + 2*cross*p[x][y]*q[x][y], 64)
                s, t = u[j]*v[1], u[j]*v[2]
                left, right = bit.EDGES[j]
                delta = cross*(int(edge == right)-int(edge == left))/2
                mean = cross*(edge in (left, right))/2
                if i == 2:
                    s, t = t, s
                assert prob == (1+s*mean+t*delta)/16
                result[i, j] += prob*bit.observation(j, u, v)
    return result


class BitTests(unittest.TestCase):
    def test_all_projector_laws_and_decoder(self):
        for edge, value in product(combinations(range(4), 2), ((1, 0), (0, 1), (0, -1))):
            pre = rates(edge, value, [(F(1), F(0))]*4)
            post = rates(edge, value, scan.PHASE)
            self.assertEqual(bit.recover(pre, post), {
                e: value if e == edge else (0, 0) for e in combinations(range(4), 2)})

    def test_all_binary_partitions(self):
        # Each of four score vectors occurs four times among 16 replies.
        # The counts below cover every possible split, up to identical scores.
        scores = list(product((-1, 1), repeat=2))
        tight = []
        for counts in product(range(5), repeat=4):
            n = sum(counts)
            if n in (0, 16):
                continue
            square = sum(sum(k*s[j] for k, s in zip(counts, scores))**2 for j in (0, 1))
            self.assertLessEqual(square, n*(16-n))
            if square == n*(16-n):
                tight.append(counts)
        self.assertEqual(len(tight), 4)
        self.assertTrue(all(sum(t) == 8 for t in tight))

    def test_all_ternary_codes_on_sign_pairs(self):
        scores = list(product((-1, 1), repeat=2))
        best = F(0)
        for code in product(range(3), repeat=4):
            trace = F(0)
            for symbol in set(code):
                group = [s for c, s in zip(code, scores) if c == symbol]
                trace += F(sum(sum(s[j] for s in group)**2 for j in (0, 1)),
                           4*len(group))
            best = max(best, trace)
        self.assertEqual(best, F(3, 2))

    def test_invalid_rate(self):
        with self.assertRaises(ValueError):
            bit.projections({(1, 0): F(11, 10), (2, 0): F(1, 2)})
