from fractions import Fraction as F
from itertools import zip_longest
from unittest import TestCase

from models.observer_ticks import (PHASES, EPS, DRIFT, TICK_ERROR, SCALE, MODEL,
                                   design, recover, sine)
from models.test_observer_projection import fixtures


def simulate(c, shift):
    values = {t:sine(t)*(2+sum(F(x)*sine(t*2**j) for j,x in enumerate(c))) for t in PHASES}
    calls = []
    def ask(t,h):
        if (t*2**14).denominator != 1 or (h*SCALE).denominator != 1:
            raise ValueError("off grid")
        direction = shift(len(calls),t,h,values[t])
        calls.append(t)
        # Exercise the combined worst-case envelope, leaving room for
        # the rational approximation to the test signal.
        return values[t] >= h+direction*(DRIFT+F(16,3)*TICK_ERROR-MODEL)
    coeff = recover(ask)
    return len(calls),sum(abs(F(x)-y) for x,y in zip_longest(c,coeff,fillvalue=0))/EPS


class Ticks(TestCase):
    def test_bound(self):
        self.assertLess(design()[1],F(87,100)*EPS)
        for name,c,shift in fixtures():
            with self.subTest(name=name):
                n,error = simulate(c,shift)
                self.assertEqual(n,273)
                self.assertLessEqual(error,design()[1]/EPS)

    def test_grid(self):
        for t in PHASES:
            self.assertEqual((t*2**14).denominator,1)
        self.assertEqual((PHASES[-1]*2**13).denominator,2)
        for k in range(2**13):
            t = F(k,2**13)
            self.assertEqual(sine(t*2**12),0)
            self.assertEqual(sine(t*2**13),0)


if __name__ == "__main__":
    for name,c,shift in fixtures():
        n,error = simulate(c,shift)
        print(name,n,float(error))
