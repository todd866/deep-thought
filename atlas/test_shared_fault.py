import unittest
from fractions import Fraction as F
from atlas.shared_fault import examples, first_panel, guarantee, mixture_error, moments, odd_error
from atlas.noisy_direction import error


class SharedFault(unittest.TestCase):
    def test_same_pairs(self):
        bad,good = examples()
        for law in [bad,good]:
            self.assertEqual(moments(law),(F(49,100),F(2,2499)))
        self.assertEqual(first_panel(good),1017)
        self.assertIsNone(first_panel(bad))
        self.assertGreater(mixture_error(1015,good),F(1,3))
        self.assertLessEqual(mixture_error(1017,good),F(1,3))
        self.assertGreater(mixture_error(2001,bad),F(1,3))
        self.assertEqual(first_panel([(F(2,3),F(0)),(F(1,3),F(1))]),1)

    def test_panel_bound(self):
        for r,n in [(0,1250),(F(1,2500),2498),(F(1,1250),3121251),(F(2,2499),None)]:
            self.assertEqual(guarantee(F(49,100),r),n)
            if n:
                b = F(1,50)
                c = b*b+(1-b*b)*r
                self.assertLessEqual(c+(1-c)/n,3*b*b)
                self.assertGreater(c+(1-c)/(n-1),3*b*b)

    def test_tail(self):
        for q in [F(0),F(1,2),F(49,100),F(1,5)]:
            for n in range(1,32,2):
                self.assertEqual(odd_error(n,q),error(n,q))

    def test_all_pairs_of_inputs(self):
        for law in examples():
            for n in (1,3,5):
                def row(x):
                    return [sum(w*((1-z)/2)**d*((1+z)/2)**(n-d) for w,z in law)
                            for d in ((x^y).bit_count() for y in range(1<<n))]
                zero = row(0)
                best = max(sum(abs(a-b) for a,b in zip(zero,row(x)))/2 for x in range(1<<n))
                self.assertEqual(best,1-2*mixture_error(n,law))
