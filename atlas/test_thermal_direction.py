import math
import unittest
from collections import defaultdict
from fractions import Fraction
from itertools import product

from test_circular_order import build_trace, min_rotation


class TestHiddenChain(unittest.TestCase):
    def test_k2_to_7(self):
        p, q = 1, 3
        r = Fraction(p, q)
        for k in range(2, 8):
            w = {}
            for x in product((-1, 1), repeat=k):
                w[x] = sum(
                    math.prod(q + p * c[i] * x[i] * c[i + 1] for i in range(k))
                    for a in product((-1, 1), repeat=k - 1)
                    for c in ((1,) + a + (-1,),)
                )
            Z = sum(w.values())
            self.assertEqual(Z, 2**(2*k-1) * q**k)
            P = {x: Fraction(v, Z) for x, v in w.items()}
            for x, px in P.items():
                self.assertEqual(px * 2**k, 1 - r**k * math.prod(x))
            for j in range(k):
                m = defaultdict(Fraction)
                for x, px in P.items():
                    m[x[:j] + x[j+1:]] += px
                self.assertEqual(set(m.values()), {Fraction(1, 2**(k-1))})
            for s in (-1, 1):
                self.assertEqual(
                    sum(px for x, px in P.items() if math.prod(x) == s),
                    (1 - s * r**k) / 2,
                )

    def test_decoder_crossover(self):
        for k in range(2, 13, 2):
            minimum = k*(k-1)//2
            for match in {max(1, minimum-1), minimum, minimum+1}:
                frequencies = defaultdict(int)
                preferred = set()
                for bits in product((0, 1), repeat=k):
                    trace = min_rotation(build_trace(bits))
                    sign = 1 if sum(bits) % 2 else -1
                    frequencies[trace] += (match+1)**k + sign*(match-1)**k
                    if sign == 1:
                        preferred.add(trace)
                agrees = all(frequencies[t] >= frequencies[min_rotation(t[::-1])]
                             for t in preferred)
                self.assertEqual(agrees, match >= minimum)

    def test_threshold_powers(self):
        for k in range(4, 1001, 2):
            minimum = k*(k-1)//2
            for match in (minimum-1, minimum):
                wins = (k+1)*(match-1)**k >= (k-3)*(match+1)**k
                self.assertEqual(wins, match == minimum)


if __name__ == "__main__":
    unittest.main()
