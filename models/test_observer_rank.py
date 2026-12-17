from fractions import Fraction as F
from itertools import zip_longest
from unittest import TestCase

from models.observer_rank import (PHASES, EPS, MODEL, TICK_ERROR, DRIFT,
                                  design, recover, rank_cap, sine)
from models.test_observer_projection import fixtures


class Rank(TestCase):
    def test_exclusions(self):
        self.assertEqual([n for n in range(1,19) if rank_cap(n) == 12], [13])
        self.assertEqual([pow(2,j,13) for j in (0,6,12)], [1,12,1])
        self.assertEqual(rank_cap(19,18),18)
        self.assertEqual(len(set(PHASES)),18)
        self.assertTrue(all((19*t)%1 == F(1,40) for t in PHASES))
        self.assertLess(design()[1],F(921,1000)*EPS)

    def test_decode(self):
        for name,c,shift in fixtures():
            with self.subTest(name=name):
                values = {t:sine(t)*(2+sum(F(x)*sine(t*2**j) for j,x in enumerate(c)))
                          for t in PHASES}
                calls = []
                def ask(t,h):
                    self.assertEqual((h*2**36).denominator,1)
                    direction = shift(len(calls),t,h,values[t])
                    calls.append(t)
                    return values[t] >= h+direction*(DRIFT+F(16,3)*TICK_ERROR-MODEL)
                result = recover(ask)
                self.assertEqual(len(calls),648)
                error = sum(abs(F(x)-y) for x,y in zip_longest(c,result,fillvalue=0))
                self.assertLessEqual(error,design()[1])
