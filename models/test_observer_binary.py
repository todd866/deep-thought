"""Probe amplitudes are generated independently of the prediction filter."""
from decimal import Decimal as D, localcontext
from math import pi, sin
from random import Random
import unittest

from models.observer_binary import observe, query_counts, replay


def amplitudes(coeff):
    with localcontext() as ctx:
        ctx.prec = 4*len(coeff)+80
        # Direct positive half-angle roots, independent of the encoder recurrence.
        cosines = [D(0)]
        sines = [D(1)]
        for _ in coeff:
            sines.append(((1-cosines[-1])/2).sqrt())
            cosines.append(((1+cosines[-1])/2).sqrt())
        yield 2+coeff[0]
        for i in range(1,len(coeff)):
            yield cosines[i]*(2+coeff[0]*cosines[i]-coeff[1]*sines[i-1]+sum(
                coeff[j]*sines[i-j] for j in range(2,i+1)))


class Binary(unittest.TestCase):
    def test_phases(self):
        coeff = [D(-4)**(-j) for j in range(12)]
        for i,y in enumerate(amplitudes(coeff)):
            t = pi/2 + (pi/2**(i+1) if i else 0)
            self.assertAlmostEqual(float(y), sin(t)*(2+sum(
                float(c)*sin(2**j*t) for j,c in enumerate(coeff))), places=13)

    def test_recovery(self):
        rng = Random(423)
        with localcontext() as ctx:
            ctx.prec = 180
            for m in [0,1,2,5,16,32,64]:
                bound = D(4)**(-m)/(3*(m+1))
                for mode in [0,1,-1,None]:
                    coeff = [D(4)**(-j)*(mode if mode is not None else
                             D(rng.randrange(-1000,1001))/1000) for j in range(m+1)]
                    truth = list(amplitudes(coeff))
                    calls = [0]*(m+1)
                    def ask(i,h):
                        calls[i] += 1
                        return truth[i] >= h
                    bits,result = observe(m, ask)
                    self.assertEqual(tuple(calls), query_counts(m))
                    self.assertEqual(result, replay(m,bits))
                    for j,(c,d) in enumerate(zip(coeff,result)):
                        self.assertLessEqual(abs(c-d),bound)
                        self.assertLessEqual(abs(d),D(4)**(-j))

    def test_contract(self):
        with self.assertRaises(ValueError):
            replay(4,())
        with self.assertRaises(TypeError):
            observe(0,lambda i,h: 1)

    def test_volume(self):
        from fractions import Fraction
        from math import prod
        from models.observer_binary import record_lower
        for m in range(2, 130):
            d = m-2
            prefixes = 4**(m-1)*4**(m-2)
            box = prod(Fraction(2,4**j) for j in range(2,m))
            ball = prod(Fraction(32,4**m*i) for i in range(1,d+1))
            ratio = max(prefixes*box/ball, 2**(m*(m-1)))
            bits = record_lower(m)
            self.assertLess(2**(bits-1), ratio)
            self.assertLessEqual(ratio, 2**bits)
            self.assertLessEqual(bits, sum(query_counts(m)))

    def test_quantized_detector(self):
        from fractions import Fraction as F
        from models.observer_binary import observe_grid, fractional_bits
        with localcontext() as ctx:
            ctx.prec = 180
            for m in (0,1,2,8,16,32,64):
                error = F(1, 3*(m+1)*4**m)
                step = F(1, 2**fractional_bits(m))
                self.assertLessEqual(step,error/1024)
                for sign in (-1,1):
                    coeff = [D(-4)**(-j)*D('0.875') for j in range(m+1)]
                    truth = dict(zip([F(1,4)]+[F(1,4)+F(1,2**(i+2)) for i in range(1,m+1)],
                                     map(F, amplitudes(coeff))))
                    def ask(phase, h):
                        self.assertEqual((h/step).denominator, 1)
                        # Simulate either extreme of the phase and residual level budget.
                        return truth[phase]+sign*error*(F(16,3)+1)/2048 >= h
                    bits,result = observe_grid(m,ask)
                    self.assertEqual(result,replay(m,bits))
                    self.assertTrue(all(abs(F(a)-F(b)) <= error for a,b in zip(coeff,result)))
