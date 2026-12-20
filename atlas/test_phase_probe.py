"""Solve the periodic orbit equations directly over rationals."""
from fractions import Fraction as F
from itertools import product
from unittest import TestCase

from atlas.test_phase_driver import back, step


def solve(word):
    # Unknowns are all 3N coordinates. Use the original recurrence,
    # without eliminating either of the two negative samples.
    n = 3*len(word)
    a = [[F(0)]*(n+1) for _ in range(n)]
    for i, row in enumerate(a):
        outer = i % 3 != 0 or word[i//3]
        row[i] = F(17 if outer else -28)
        row[(i-1) % n] = row[(i+1) % n] = F(-4)
        row[-1] = F(-15 if i % 3 else 15 if outer else 0)
    for j in range(n):
        pivot = a[j][j]
        a[j] = [x/pivot for x in a[j]]
        for i in range(n):
            if i != j and a[i][j]:
                a[i] = [x-a[i][j]*y for x, y in zip(a[i], a[j])]
    return [row[-1] for row in a]


class ProbeTest(TestCase):
    def test_periodic_hidden_words(self):
        for period in range(1, 6):
            seeds = set()
            for word in product((False, True), repeat=period):
                orbit = solve(word)
                p = orbit[-1], orbit[0]
                seeds.add(p)
                for i, x in enumerate(orbit):
                    self.assertEqual(p[1], x)
                    self.assertEqual(x > 0, i % 3 == 0)
                    if i % 3 == 0:
                        for u in (F(524, 500), F(525, 500), F(526, 500)):
                            probe = step((p[0]-u, p[1]))
                            self.assertEqual(probe[1] > 0, word[i//3])
                            a, b = back(probe)
                            self.assertEqual((a+u, b), p)
                    p = step(p)
                self.assertEqual(p, (orbit[-1], orbit[0]))
            self.assertEqual(len(seeds), 2**period)
