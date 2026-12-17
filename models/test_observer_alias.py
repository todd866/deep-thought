from fractions import Fraction as F
from itertools import zip_longest
from unittest import TestCase

from models.observer_alias import PHASES, EPS, MODEL, design, recover, sine, minimum, distinguishes
from models.observer_ticks import DRIFT, TICK_ERROR
from models.test_observer_projection import fixtures


def simulate(c, shift):
    values = {t:sine(t)*(2+sum(F(x)*sine(t*2**j) for j,x in enumerate(c))) for t in PHASES}
    calls = []
    def ask(t,h):
        if (29*t).denominator != 1 or (h*2**36).denominator != 1:
            raise ValueError("off grid")
        direction = shift(len(calls),t,h,values[t])
        calls.append(t)
        return values[t] >= h+direction*(DRIFT+F(16,3)*TICK_ERROR-MODEL)
    coeff = recover(ask)
    return len(calls),sum(abs(F(x)-y) for x,y in zip_longest(c,coeff,fillvalue=0))/EPS


class Alias(TestCase):
    def test_clock(self):
        self.assertEqual([minimum(m) for m in (5,12,16,32,64,128)], [13,29,37,67,131,263])
        self.assertFalse(any(distinguishes(12,n) for n in range(1,29)))
        self.assertFalse(distinguishes(12,32))
        self.assertTrue(distinguishes(13,29))
        for m in range(5,129):
            n = 3
            while n < 3*(m+1):
                n *= 3
            self.assertTrue(distinguishes(m,n))
            self.assertFalse(distinguishes(m,2**(m+1)))
            self.assertTrue(distinguishes(m,2**(m+2)))

    def test_collisions(self):
        for m in range(5,34):
            for n in range(1,4*m+3):
                residue = pow(2,m,n)
                bad = 2*residue%n == 0 or any((residue-s*pow(2,j,n))%n == 0
                                             for j in range(m) for s in (-1,1))
                self.assertEqual(distinguishes(m,n),not bad)

    def test_recovery(self):
        self.assertLess(design()[1],F(91,100)*EPS)
        for name,c,shift in fixtures():
            with self.subTest(name=name):
                count,ratio = simulate(c,shift)
                self.assertEqual(count,504)
                self.assertLessEqual(ratio,design()[1]/EPS)


if __name__ == "__main__":
    for name,c,shift in fixtures():
        count,ratio = simulate(c,shift)
        print(name,count,float(ratio))
