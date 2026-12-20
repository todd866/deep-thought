"""Chronological execution on a single half-unit clock."""
from cmath import exp
from unittest import TestCase

from atlas.test_finite_bits import read


def schedule(n, multiplier=11):
    return sorted(((2*multiplier << r) + (1 << (i-1) if i else 0), i, r)
                  for i in range(2*n+1) for r in range(2*n))


class FixedGapTest(TestCase):
    def test_clock(self):
        for n in (1, 2, 10, 32, 100):
            events = schedule(n)
            ticks = [t for t, _, _ in events]
            self.assertEqual(len(set(ticks)), 2*n*(2*n+1))
            self.assertLessEqual(ticks[-1], 12*4**n)
            self.assertEqual(min(b-a for a, b in zip(ticks, ticks[1:])), 1)
        naive = schedule(4, multiplier=1)
        self.assertLess(len(set(t for t, _, _ in naive)), len(naive))

    def test_online(self):
        for d in (0, 3, 8):
            n = d+10
            bound = 2**(-d-8)
            x = [2**-j*exp(1j*0.71*j) for j in range(n+8)]
            count = [0]*(2*n+1)
            center = [0.]*(2*n+1)
            for tick, i, r in schedule(n):
                self.assertEqual(r, count[i])
                count[i] += 1
                target = read(x, 1 << (i-1) if i else 0)+1
                # Force the threshold in the wrong direction whenever possible.
                noisy = read(x, tick)+1+(bound if center[i] >= target else -bound)
                k = r//2
                step = (4 if r%2 else 8)*2**-k
                center[i] += step if center[i] < noisy else -step
                radius = (8 if r%2 else 12)*2**-k+bound
                self.assertLessEqual(abs(center[i]-target), radius+1e-12)
            self.assertEqual(count, [2*n]*(2*n+1))
