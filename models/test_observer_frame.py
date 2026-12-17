from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from functools import lru_cache
import unittest

from models.observer_frame import plan, recover, _sin, _atan_inv


class Frame(unittest.TestCase):
    def test_residues(self):
        for m in range(2,513):
            last,n,counts,bits,den = plan(m)
            residues = {s*pow(2,j,n)%n for j in range(last-1) for s in (-1,1)}
            self.assertEqual(len(residues), 2*(last-1))
            self.assertGreaterEqual(2**bits,last+2)
            self.assertGreaterEqual(4**last,den)
            self.assertLessEqual(last-1,2*(den//(16*4**m))**2)
            for i,b in enumerate(counts):
                self.assertLessEqual(16*den+16*4**i, 2**b*4**i)

    def test_adversarial(self):
        with localcontext() as ctx:
            ctx.prec = 170
            pi = 16*_atan_inv(5)-4*_atan_inv(239)
            self.assertLess(abs(_sin(pi)),D('1e-160'))
            @lru_cache(None)
            def sinusoid(turn):
                return _sin(2*pi*turn.numerator/turn.denominator)
            for m in (2,8,16,32,64):
                last,n,counts,bits,den = plan(m)
                eps = D(4)**(-m)
                coeff = [D(0),D(0)]+[D('1.5')*eps*(-1)**j/(m-1) for j in range(2,m+1)]
                coeff += [D(-4)**(-j) for j in range(m+1,last+8)]
                calls = []
                @lru_cache(None)
                def truth(t):
                    return sinusoid(t)*(2+sum(x*sinusoid(t*2**j%1)
                                              for j,x in enumerate(coeff)))
                def ask(t,h):
                    calls.append(t)
                    delta = D(1)/(32*den)
                    return truth(t) >= h+(delta if truth(t) >= h else -delta)
                result = recover(m,ask)
                self.assertEqual(len(calls),sum(counts)+n*bits)
                error = sum(abs(a-b) for a,b in zip(coeff,result))+D(4)**(-last)/3
                self.assertLessEqual(error,eps)
