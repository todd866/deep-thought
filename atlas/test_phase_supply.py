"""Independent finite checks of phase supply and ambiguity."""
from itertools import product, combinations
from math import gcd, lcm
import unittest


class PhaseSupply(unittest.TestCase):
    def test_joint_coverage(self):
        for clocks in combinations(range(1, 11), 3):
            D = lcm(*clocks)
            for m in range(1, 21):
                offsets = {t % m for t in range(0, lcm(D,m), D)}
                self.assertEqual(len(offsets), m // gcd(m,D))
                # The observer counts wraps of the selected joint grid.
                phase = {}
                for t in range(2*lcm(D,m)):
                    key = (t % D, (t//D) % len(offsets))
                    self.assertEqual(phase.setdefault(key,t % m), t % m)

    def test_separate_and_joint(self):
        self.assertEqual(min(12//gcd(12,d) for d in (4,6)),2)
        self.assertEqual(12//gcd(12,lcm(4,6)),1)

    def test_full_phase_ambiguity(self):
        for n in range(1, 6):
            for word in product((0,1), repeat=n):
                for m in range(1, 12):
                    length = n*m+1
                    row = (1,0,0)+(word+(0,)*(length-n))*m
                    phases = {i % m for i in range(3,len(row)-n+1)
                              if row[i:i+n] == word}
                    self.assertEqual(phases,set(range(m)))
