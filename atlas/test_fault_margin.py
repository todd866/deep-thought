import unittest
from fractions import Fraction as F
from atlas.fault_margin import witness, certificate


class Margin(unittest.TestCase):
    def test_moments(self):
        for d in range(1, 16):
            for r in range(1, d+1):
                a, b = witness(d, r)
                for law in (a, b):
                    self.assertEqual(sum(w for w, z in law), 1)
                    self.assertEqual(sum(w*z for w, z in law), F(1, 50))
                    self.assertTrue(all(w > 0 and F(r*r, 20*d*d) <= z <= F(1, 10)
                                        for w, z in law[1:]))
                for i in range(1, d+2):
                    diff = sum(w*z**i for w, z in a)-sum(w*z**i for w, z in b)
                    self.assertEqual(diff == 0, i <= d)

    def test_margin(self):
        for d in (1, 3, 10, 100):
            for k in (17, 33, 34, 85, 1700, 2000):
                n, (a, b) = certificate(d, k)
                r = min(d, k//17)
                self.assertEqual(a[0][0], F(2, 3))
                self.assertGreaterEqual(min(n*z*z/2 for w, z in b[1:]), 20*r)
                self.assertGreaterEqual((1-b[0][0])*(1-F(2, 2**(20*r))),
                                        F(1, 3)+F(1, 2**k))

    def test_invalid(self):
        for args in [(0, 17), (3, 16)]:
            with self.assertRaises(ValueError):
                certificate(*args)
