"""Finite checks independent of the Lean proof."""
from itertools import product
from math import gcd, lcm
import unittest


def cost(m, D, w):
    g = gcd(m, D)
    return min(g, max(1, D-w)) * (m//g)


def pulse(D, i):
    return int((i+1) % D == 0)


class PulseRead(unittest.TestCase):
    def test_binary_output(self):
        for D, m in product(range(1, 17), repeat=2):
            q = m//gcd(m, D)
            L = lcm(D, m)
            y = 0
            bits = []
            for i in range(2*L):
                a = pulse(D, i)
                y = (y+a) % q
                bits.append(int(a and y == 0))
                self.assertEqual(bits[-1], pulse(L, i))
            self.assertEqual(len({tuple(bits[i:i+L-1]) for i in range(L)}), L)
            if m > 1:
                self.assertEqual(bits[:L-2], bits[1:L-1])

    def test_reversible_deadlines(self):
        for D, m in product(range(1, 14), repeat=2):
            for w in range(1, D+3):
                H = max(1, D-w)
                Q = m//gcd(m, D)
                r = cost(m, D, w)
                def move(y, a):
                    if r == m:
                        return (y+1) % m
                    offset, block = divmod(y, Q)
                    return ((offset+1-D*a) % H)*Q + (block+a) % Q
                for bit in (0, 1):
                    self.assertEqual({move(y, bit) for y in range(r)}, set(range(r)))
                seen = {}
                y = 0
                for t in range(2*lcm(m, D)):
                    key = y, tuple(pulse(D, t+h) for h in range(w))
                    self.assertEqual(seen.setdefault(key, t % m), t % m)
                    y = move(y, pulse(D, t))

    def test_all_small_machines(self):
        # The entire state and sensor are the most informative possible output.
        # Include irreversible transitions and discard the transient.
        for size in (1, 2, 3):
            for rule in product(range(size), repeat=2*size):
                for D in range(1, 7):
                    y = 0
                    visits = {}
                    while (len(visits) % D, y) not in visits:
                        t = len(visits)
                        visits[t % D, y] = t
                        y = rule[y + size*pulse(D, t)]
                    start = visits[len(visits) % D, y]
                    period = len(visits)-start
                    for w in range(1, D+1):
                        groups = {}
                        gap = period
                        for (offset, state), t in visits.items():
                            if t >= start:
                                key = state, tuple(pulse(D,offset+h) for h in range(w))
                                gap = gcd(gap, t-groups.setdefault(key,t))
                        for m in range(1, 10):
                            if gap % m == 0:
                                self.assertLessEqual(cost(m,D,w),size)
