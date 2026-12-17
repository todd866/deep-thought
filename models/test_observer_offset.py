from fractions import Fraction as F
from itertools import zip_longest
from unittest import TestCase

from models.observer_offset import PHASES, EPS, MODEL, design, recover, sine
from models.observer_ticks import DRIFT, TICK_ERROR
from models.test_observer_projection import fixtures


def simulate(c, shift):
    values = {t:sine(t)*(2+sum(F(x)*sine(t*2**j) for j,x in enumerate(c))) for t in PHASES}
    calls = []
    def ask(t,h):
        if (4096*t)%1 != F(1,4) or (h*2**36).denominator != 1:
            raise ValueError("off grid")
        direction = shift(len(calls),t,h,values[t])
        calls.append(t)
        return values[t] >= h+direction*(DRIFT+F(16,3)*TICK_ERROR-MODEL)
    coeff = recover(ask)
    return len(calls),sum(abs(F(x)-y) for x,y in zip_longest(c,coeff,fillvalue=0))/EPS


class Offset(TestCase):
    def test_grid(self):
        for m in range(5,25):
            n = 2**m
            # Frequencies below Nyquist are disjoint including reflections.
            residues = {s*2**j % n for j in range(m-1) for s in (-1,1)}
            self.assertEqual(len(residues | {0,n//2}),2*m)
        self.assertEqual(len(set(PHASES)),13)
        self.assertLess(design()[1],F(975,1000)*EPS)

    def test_decode(self):
        for name,c,shift in fixtures():
            with self.subTest(name=name):
                queries,ratio = simulate(c,shift)
                self.assertEqual(queries,429)
                self.assertLessEqual(ratio,design()[1]/EPS)


if __name__ == "__main__":
    for name,c,shift in fixtures():
        count,ratio = simulate(c,shift)
        print(name,count,float(ratio))
