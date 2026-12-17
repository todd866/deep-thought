"""Drive the actual binary observer on both masked harmonic inputs."""
from decimal import Decimal as D, localcontext
import unittest

from models.observer_binary import observe
from models.test_observer_binary import amplitudes


class HiddenTail(unittest.TestCase):
    def test_same_transcript_incompatible_peak(self):
        with localcontext() as ctx:
            ctx.prec = 150
            for m in (3, 8, 16, 32, 64):
                eps = D(4)**(-m)
                a = D('1.5')*eps/(m-1)
                baseline = list(amplitudes([D(0)]*(m+1)))
                records = []
                for sign in (-1, 1):
                    cs = [D(0),D(0)] + [sign*(-1)**j*a for j in range(2,m+1)]
                    for j,c in enumerate(cs):
                        self.assertLessEqual(abs(c), D(4)**(-j))
                    actual = list(amplitudes(cs))
                    shifts = [y-x for x,y in zip(baseline,actual)]
                    self.assertLessEqual(max(map(abs,shifts)),a)
                    # Compare exact decimal margins after shifting the threshold.
                    def ask(i,h):
                        return actual[i]-shifts[i] >= h
                    records.append(observe(m,ask))
                    # At 2π/3 the carrier times harmonic j is (-1)^j * 3/4.
                    deviation = sum(D('0.75')*(-1)**j*c for j,c in enumerate(cs))
                    self.assertGreater(sign*deviation,eps)
                self.assertEqual(records[0],records[1])
