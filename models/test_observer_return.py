from fractions import Fraction as F
from itertools import zip_longest
from unittest import TestCase

from models.observer_period import minimum, period, returning_origin
from models.observer_return import PHASES, UNIT, design, recover, sine
from models.test_observer_projection import fixtures


class Return(TestCase):
    def test_geometry(self):
        for n in range(3,401):
            v,h,s = period(n)
            if h < 3:
                continue
            t = returning_origin(n)
            self.assertTrue(F(1,12) <= n*t <= F(5,12))
            self.assertEqual((2**v*(4**h-1)*t).denominator,1)
            for j in range(v,v+h):
                diff = 2*(s*2**(j+h)-2**j)*t
                self.assertGreaterEqual(abs(diff-round(diff)),F(1,7))
        for m in range(5,201):
            self.assertGreaterEqual(period(minimum(m))[1],3)

    def test_benchmarks(self):
        for m in (16,17):
            eps = F(1,4**m)
            _,bound,drift = design(m)
            self.assertLess(bound,eps)
            for name,c,shift in fixtures():
                with self.subTest(m=m,name=name):
                    values = {t:sine(t)*(2+sum(F(x)*sine(t*2**j) for j,x in enumerate(c)))
                              for t in PHASES}
                    calls = []
                    def ask(t,h):
                        self.assertEqual((h*2**(2*m+12)).denominator,1)
                        direction = shift(len(calls),t,h,values[t])
                        calls.append(t)
                        return values[t] >= h+direction*(drift+eps/768-6*UNIT)
                    result = recover(m,ask)
                    self.assertEqual(len(calls),19*(2*m+12))
                    error = sum(abs(F(x)-y) for x,y in zip_longest(c,result,fillvalue=0))
                    self.assertLessEqual(error,bound)
