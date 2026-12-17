"""Integer Gaussian amplitudes, with phases from Pythagorean triples."""
from itertools import product
import unittest


def label(g, sign, x, y, radius):
    state = {}
    for a in (0, 1):
        state[a, a ^ g, 0, 0] = radius * (1 if sign == 1 else (-1)**a)
        state[a, a ^ g, 1, 1] = complex(x, sign*y) * ((-1)**a if sign == 1 else 1)
    return state


def reduction(states, weights, mask):
    out = {}
    def project(x, m):
        return tuple(t for i, t in enumerate(x) if m & (1 << i))
    for state, weight in zip(states, weights, strict=True):
        for x, y in product(state, repeat=2):
            if project(x, 15 ^ mask) != project(y, 15 ^ mask):
                continue
            key = project(x, mask), project(y, mask)
            out[key] = out.get(key, 0) + weight*state[x]*state[y].conjugate()
    return {key: v for key, v in out.items() if v}


class Twins(unittest.TestCase):
    def test_square(self):
        for x, y, radius in [(1, 0, 1), (4, 3, 5), (3, 4, 5), (0, 1, 1)]:
            for b in range(6):
                a = 10-b
                if a*y < b*radius:
                    continue
                norm = 40*radius**2
                labels = [[label(0, s, x, y, radius), label(1, s, 0, radius, radius)]
                          for s in (1, -1)]
                for mask in range(16):
                    p, q = [reduction(l, (a, b), mask) for l in labels]
                    self.assertEqual(sum(v for (i, j), v in p.items() if i == j), norm)
                    if mask.bit_count() <= 2:
                        self.assertEqual(p, q)
                    elif mask in (7, 11, 15):
                        self.assertEqual(sum(p[k]*q.get(k[::-1], 0) for k in p), 0)
                    else:
                        # Two zero-diagonal Hermitian 2x2 blocks. Each contributes
                        # the absolute value of its upper entry to trace distance.
                        delta = {k: p.get(k, 0)-q.get(k, 0) for k in p.keys() | q.keys()}
                        for (i, j), v in delta.items():
                            if v:
                                self.assertEqual(i[0], j[0])
                                self.assertEqual({i[1:], j[1:]}, {(0, 0), (1, 1)})
                                self.assertEqual(v, delta[j, i].conjugate())
                                self.assertEqual(v.real, 0)
                        distance = sum(abs(v.imag) for (i, j), v in delta.items() if i < j)
                        self.assertEqual(distance, 4*radius*(a*y+(1 if mask == 13 else -1)*b*radius))
                    if mask == 15:
                        for matrix in (p, q):
                            self.assertEqual(sum(v*v.conjugate() for v in matrix.values()),
                                             (a*a+b*b)*(4*radius**2)**2)
