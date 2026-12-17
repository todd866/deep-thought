from fractions import Fraction as F
from itertools import product, zip_longest
from random import Random
from unittest import TestCase

from models.test_observer_projection import fixtures
from models.observer_vertex import (PHASES, EPS, MODEL, TICK_ERROR, DRIFT,
                                    design, recover, gain, sine, dot)


class Vertex(TestCase):
    def test_primal_matches_dual(self):
        rng = Random(19)
        for n,m in product(range(1,6), repeat=2):
            matrix = [[F(rng.randrange(-5,6),rng.randrange(1,10)) for _ in range(m)]
                      for _ in range(n)]
            direct = max(sum(abs(dot(row,signs)) for row in matrix)
                         for signs in product((-1,1),repeat=m))
            self.assertEqual(gain(matrix),direct)

    def test_gain(self):
        matrix,bound = design()
        self.assertLess(bound,F(862,1000)*EPS)
        self.assertLess(gain(matrix),30)
        self.assertGreater(sum(abs(x) for row in matrix for x in row),54)
        self.assertTrue(all(t*19%1 == F(20,81) for t in PHASES))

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
                self.assertEqual(len(calls),627)
                error = sum(abs(F(x)-y) for x,y in zip_longest(c,result,fillvalue=0))
                self.assertLessEqual(error,design()[1])
