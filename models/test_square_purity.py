"""Exact verification of the swap certificate and the logical Pauli witnesses."""
import unittest


def symplectic(p, q):
    return ((p[0] & q[1]).bit_count() + (p[1] & q[0]).bit_count()) % 2


def support(p):
    return p[0] | p[1]


class Purity(unittest.TestCase):
    def test_logical_axes(self):
        generators = [(7, 0), (11, 0), (0, 13)]
        axes = [(0, 3), (2, 0), (2, 3)]
        for i, (p, g) in enumerate(zip(axes, [generators[2], generators[0], generators[2]])):
            for q in generators:
                self.assertEqual(symplectic(p, q), 0)
            for j, q in enumerate(axes):
                self.assertEqual(symplectic(p, q), int(i != j))
            self.assertIn(support(p), (2, 3))
            self.assertEqual(support((p[0] ^ g[0], p[1] ^ g[1])), (14, 5, 14)[i])

    def test_dual_identity(self):
        # Use M_empty = h_empty = 1. All other entries vary independently.
        for k in range(31):
            m = [1]+[int(i == k) for i in range(1, 16)]
            h = [1]+[int(i+15 == k) for i in range(1, 16)]
            l = [a-b for a, b in zip(m, h)]
            def w(j, values):
                return sum((-1)**((j & s).bit_count())*v for s, v in enumerate(values))
            b = sum((-1)**(3-s.bit_count()) * 2**s.bit_count()*m[s]
                    for s in range(0, 16, 2))
            sites = (2, 4, 8)
            lhs = (6*sum(w(j, m) for j in (7, 11, 13, 15)) + b
                   + 28*m[1]+14*sum(m[i] for i in sites)-35
                   + 4*sum(w(j, h) for j in (3, 5, 9)) + 8*w(14, h))
            rhs = (8-12*m[15]+4*h[15]+4*l[1]+20*l[14]
                   + 12*sum(l[1 | i]+h[15 ^ i] for i in sites)
                   + 4*sum(l[i]-l[14 ^ i] for i in sites))
            self.assertEqual(lhs, rhs)
