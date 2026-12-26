import unittest
from fractions import Fraction as F
from atlas.fault_order import twins, pattern, peak, bounds
from atlas.shared_fault import moments, odd_error


class FaultOrder(unittest.TestCase):
    def test_exact_laws(self):
        for d in list(range(1,13))+[20,50,100]:
            a,b = twins(d)
            for law in a,b:
                self.assertEqual(moments(law)[0],F(49,100))
            self.assertGreaterEqual(a[0][0],F(4,5))
            self.assertEqual(a[0][1],0)
            self.assertEqual(min(z for w,z in b),F(1,201*d*d))
            self.assertEqual(sum(w*peak(d,z) for w,z in a),sum(w*peak(d,z) for w,z in b))
            self.assertNotEqual(pattern(a,d+1,0),pattern(b,d+1,0))

    def test_all_patterns(self):
        for d in range(1,13):
            a,b = twins(d)
            for n in range(1,d+1):
                for h in range(n+1):
                    self.assertEqual(pattern(a,n,h),pattern(b,n,h))

    def test_witness(self):
        for d in range(1,18):
            for j in range(41):
                z = F(j,40)
                k = peak(d,z)
                self.assertGreaterEqual(k,0)
                self.assertLessEqual(k,1)
                self.assertLessEqual(k*z,F(1,(d+1)**2))
                for t in (1,3,5):
                    signal = 1-2*odd_error(t*t,(1-z)/2)
                    self.assertLessEqual(signal,t*z)
                    self.assertLessEqual(signal+k,1+F(t,(d+1)**2))

    def test_size(self):
        for d in (1,5,10,100):
            lo,hi = bounds(d)
            self.assertLess(lo-1,F(4,225)*(d+1)**4)
            self.assertGreaterEqual(lo,F(4,225)*(d+1)**4)
            self.assertEqual(hi*F(1,201*d*d)**2,3)
