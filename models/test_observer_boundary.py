from fractions import Fraction as F
from itertools import product
import unittest

from models.observer_boundary import depth, locate, grid, grid_plan


class Boundary(unittest.TestCase):
    def test_all_paths(self):
        for d in (F(0),F(1,8),F(15,64),F(63,256)):
            e = F(1,4)
            k = depth(1,e,d)
            self.assertLess((e-d)*2**(k-1),1-d)
            self.assertLessEqual(1-d,(e-d)*2**k)
            for path in product((False,True), repeat=k):
                lo, hi = F(-1), F(1)
                bits = iter(path)
                def ask(h):
                    nonlocal lo, hi
                    bit = next(bits)
                    if bit:
                        lo = max(lo,h-d)
                    else:
                        hi = min(hi,h+d)
                    return bit
                answer = locate(ask,0,1,e,d)
                self.assertLessEqual(max(answer-lo,hi-answer), e)

    def test_grid(self):
        e,d = F(1,4),F(1,8)
        n,k = grid_plan(e,d)
        calls = []
        def ask(t,h):
            calls.append(t)
            return 3*t >= h + (d if len(calls)%2 else -d)
        out = grid(ask,e,d)
        self.assertEqual(len(calls), n*k)
        for i,value in enumerate(out):
            self.assertLessEqual(abs(value-F(3*i,n))+F(64,3*n), e)
        with self.assertRaises(ValueError):
            grid_plan(e,e)
