from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from unittest import TestCase

from models.square_idle import optimal, tape_step, weights


class IdleTest(TestCase):
    def test_hidden_and_visible_clock(self):
        # Evolve the entire joint law on a finite ring too large to wrap.
        for n in range(6):
            for advance in (False,True):
                law = Counter()
                for s in (-1,1):
                    for noise in product((-1,1),repeat=n+1):
                        law[s,tape_step((1,)+noise,s,advance)] += 1
                for _ in range(n):
                    new = Counter()
                    for (s,tape),mass in law.items():
                        for c in (-1,0,1):
                            new[s,tape_step(tape,c,advance)] += mass*(3 if c else 2)
                    law = new
                best = sum(max(law[1,t],law[-1,t]) for t in set(t for s,t in law))
                self.assertEqual(F(best,sum(law.values())),1 if advance else optimal(n))

    def test_every_four_state_machine(self):
        # The prepared states are 0,1. Optimize the final display separately
        # at each deadline for every pair of permutation updates.
        for plus,minus in product(permutations(range(4)),repeat=2):
            delta = [int(plus.index(i)<2)-int(minus.index(i)<2) for i in range(4)]
            for t in range(5):
                acc = F(1,2)+F(sum(map(abs,delta)),8*8**t)
                self.assertLessEqual(acc, optimal(t))
                delta = [2*delta[i]+3*delta[plus.index(i)]+3*delta[minus.index(i)]
                         for i in range(4)]

    def test_rates(self):
        for n in range(9):
            for q in (F(1,2),F(3,4),F(9,10)):
                bias = 2*optimal(n,q)-1
                squares = sum(w*w for w in weights(n,q))
                self.assertLessEqual(bias*bias,squares)
                self.assertGreaterEqual(3*bias*bias,squares)
