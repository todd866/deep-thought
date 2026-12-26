import unittest
from fractions import Fraction as F
from math import log1p
from atlas.fault_audit import hard_pair, assay
from atlas.fault_order import pattern


class Audit(unittest.TestCase):
    def test_laws(self):
        for d in [*range(2, 16), 32, 100]:
            a, b = hard_pair(d)
            self.assertEqual(a[-1], b[-1])
            self.assertGreaterEqual(a[0][0], F(4, 5))
            self.assertEqual(a[0][1], 0)
            self.assertEqual(min(z for w, z in b), F(1, 20000*d*d))
            for law in (a, b):
                self.assertTrue(all(w > 0 and 0 <= z <= 1 for w, z in law))
                self.assertEqual(sum(w for w, z in law), 1)
                self.assertEqual(sum(w*z for w, z in law), F(1, 50))
                main = [(w*F(10, 9), z) for w, z in law[:-1]]
                self.assertLessEqual(sum(w*z*z for w, z in main), F(1, 100000*d**4))
                self.assertTrue(all(z*z <= F(1, 2) for w, z in main))
            for k in range(1, d+2):
                self.assertEqual(sum(w*z**k for w, z in a)==sum(w*z**k for w, z in b),
                                 k <= d)

    def test_stopping(self):
        # Under fair signs stop at the first minus or at the cap.
        for d in (2, 4, 8):
            for law in hard_pair(d):
                main = [(w*F(10, 9), z) for w, z in law[:-1]]
                cap = 12
                paths = [(k, 1) for k in range(1, cap+1)]+[(cap, 0)]
                cost = sum(-2**(-k)*log1p(float(2**k*pattern(main, k, h)-1))
                           for k, h in paths)
                reads = sum(F(k, 2**k) for k, h in paths)
                self.assertLessEqual(cost, float(reads/(100000*d**4))+1e-15)
                self.assertGreaterEqual(cost, -1e-15)

    def test_assay(self):
        self.assertFalse(assay([5]*192, 10))
        self.assertTrue(assay([6]*68+[5]*124, 10))
        self.assertFalse(assay([6]*67+[5]*125, 10))
        with self.assertRaises(ValueError):
            assay([2], 1)
        with self.assertRaises(ValueError):
            hard_pair(1)
