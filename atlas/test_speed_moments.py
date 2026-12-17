"""Exact launch derivatives, indexed by half the derivative order."""
from fractions import Fraction as Q
from math import comb
import unittest


def product(a, b, k):
    return sum(comb(2*k, 2*j)*a[j]*b[k-j] for j in range(k+1))


def trace(law, count):
    n = sum(law.values())
    c = [Q(2)]
    paths = {z: ([Q(1)], [Q(z)], []) for z in law}
    for k in range(count):
        for u, w, r in paths.values():
            r.append(int(k == 0) - product(u, u, k))
            u.append(product(c, r, k) - product(w, u, k))
            w.append(2*sum(comb(2*k+1, 2*j)*c[j]*u[k+1-j] for j in range(k+1)))
        c.append(sum(law[z]*paths[z][0][-1] for z in law)/n)
    return c


def direct(speeds, count):
    # Independent full derivatives of cos, sin and signed velocity.
    paths = [([Q(1)], [Q(0)], [Q(v)]) for v in speeds]
    c = [Q(2)]
    for k in range(2*count):
        def conv(a, b):
            return sum(comb(k, j)*a[j]*b[k-j] for j in range(k+1))
        for u, s, v in paths:
            u.append(-conv(s, v))
            s.append(conv(u, v))
            v.append(-conv(c, s))
        c.append(sum(u[-1] for u, _, _ in paths)/len(paths))
    return c


class Launch(unittest.TestCase):
    def test_independent(self):
        full = direct([0, -1, 1, 3], 10)
        self.assertEqual(full[1::2], [0]*10)
        self.assertEqual(full[::2], trace({0: 2, 1: 4, 9: 2}, 10))

    def test_four(self):
        left = trace({0: 1, Q(16, 3): 3}, 3)
        right = trace({Q(8, 3): 3, 8: 1}, 3)
        self.assertEqual(left[:3], [2, -4, Q(160, 3)])
        self.assertEqual(left[:3], right[:3])
        self.assertEqual(left[3]-right[3], Q(256, 9))

    def test_sharp(self):
        for d in range(2, 8):
            m = 2*d-1
            a, b = [trace({Q(8*j, m): comb(m, j)
                           for j in range(p, m+1, 2)}, m) for p in (0, 1)]
            self.assertEqual(a[1], -4)
            self.assertEqual(a[:-1], b[:-1])
            self.assertNotEqual(a[-1], b[-1])

    def test_adjacent_coupling(self):
        for m in range(3, 102, 2):
            counts = [0]*(m+1)
            inverse = Q(0)
            for j in range(m):
                weight = comb(m-1, j)
                counts[j] += weight
                counts[j+1] += weight
                inverse += Q(weight, (j+1)*2**(m-1))
            self.assertEqual(counts, [comb(m, j) for j in range(m+1)])
            self.assertEqual(inverse, (2-Q(1, 2**(m-1)))/m)
            self.assertLess(Q(8, m)*inverse, Q(16, m*m))


class SparseInformation(unittest.TestCase):
    def test_discrete_transport(self):
        # Enumerate all overlap counts after replication to a common square size.
        for a in range(2, 10):
            for b in range(a, 12):
                size = (a*b)**2
                costs = [Q((b*b-j)*(2*a)**2 + (a*a-j)*(2*b)**2
                           + j*(2*b-2*a)**2, size) for j in range(a*a+1)]
                self.assertEqual(min(costs), costs[-1])
                self.assertEqual(costs[-1], 8*(1-Q(a, b)))

    def test_known_size_pack(self):
        for m in range(2, 11):
            for b in (2, 3, 10):
                sizes = [100*b**(2*i) for i in range(m)]
                self.assertTrue(all(sizes[-1] % n == 0 for n in sizes))
                # Nested hot sets simultaneously maximise all cross moments.
                second = sum(Q(4, b**abs(i-j)) for i in range(m)
                             for j in range(m))/m**2
                self.assertLessEqual(second, Q(4, m)+Q(4, b))
