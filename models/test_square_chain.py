from fractions import Fraction as F
import unittest

if __package__:
    from . import square_chain as chain, square_freedom as geom, square_intervals as audit
else:
    import square_chain as chain, square_freedom as geom, square_intervals as audit


class ChainTests(unittest.TestCase):
    def test_finite_and_limiting_tolerances(self):
        for k in range(1,7):
            rows = chain.window(k)
            result = geom.geometry(rows)
            opt = result["optimum"]
            self.assertEqual((opt["degree"], F(opt["ratio"])), chain.cutoff(k))
            self.assertEqual(result["dimension"], 0)
            common = geom.geometry(audit.relax(rows, F(1,3)))
            self.assertEqual(common["dimension"], 4*k+1)

    def test_sharp_center_bounds(self):
        for k in (1, 3, 7):
            for e in (F(1,3), F(334,1000), F(7,20), F(3,8)):
                rows = audit.relax(chain.window(k), e)
                _,lo,hi = chain.center(e, k)
                for x in (lo,hi,lo-F(1,1000000),hi+F(1,1000000)):
                    result = audit.solve(rows+[("0","0",x,x)])
                    self.assertEqual("squares" in result, lo <= x <= hi)

    def test_pin_selection(self):
        self.assertEqual(chain.center(F(1,3)), (None,F(1,4),F(1,4)))
        for n in (5,6,7,10,53,112):
            a = F(n*n,n*n-1)
            e = (2*a-1)/(2*a+1)
            j,lo,hi = chain.center(e)
            self.assertEqual(j, max(1,n-5))
            self.assertEqual((lo,hi), chain.center(e, j+1)[1:])
            self.assertLess(lo,hi)
            self.assertLessEqual(a**j*chain.r(j), a**(j+1)*chain.r(j+1))
