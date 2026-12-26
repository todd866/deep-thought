import unittest
from fractions import Fraction as F
from math import comb
from atlas.fault_edge import edge_pair


def moment(law, k):
    return sum(w*z**k for w, z in law)


class FaultEdge(unittest.TestCase):
    def test_matching(self):
        for d in [*range(1, 13), 32, 100]:
            a, b = edge_pair(d)
            self.assertEqual(a[0], (F(2, 3), 0))
            self.assertEqual(a[0][0]-b[0][0], F(1, 100*8**(d+1)))
            for law in (a, b):
                self.assertEqual(moment(law, 0), 1)
                self.assertEqual(moment(law, 1), F(1, 50))
                self.assertTrue(all(w > 0 and F(1, 20) <= z <= F(1, 10)
                                    for w, z in law[1:]))
            for k in range(d+1):
                self.assertEqual(moment(a, k), moment(b, k))
            self.assertNotEqual(moment(a, d+1), moment(b, d+1))

    def test_majority_floor(self):
        for d in range(1, 13):
            n = 2*d-1
            for i in range(21):
                q = F(i, 40)
                err = sum(comb(n, k)*q**k*(1-q)**(n-k) for k in range(d, n+1))
                self.assertGreaterEqual(2*err, (2*q)**d)

    def test_success_certificate(self):
        for d in (1, 2, 7, 12, 32):
            _, b = edge_pair(d)
            tail = F(399, 400)**(3200*(d+1))
            self.assertGreater((1-b[0][0])*(1-2*tail), F(1, 3))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            edge_pair(0)
