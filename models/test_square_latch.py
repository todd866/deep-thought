from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from unittest import TestCase

from models.square_latch import accuracy, masses, step, symbol, wave


class LatchTest(TestCase):
    def test_local_ring(self):
        for n in range(3,10):
            for bits in product(range(2),repeat=n):
                stages = list(wave(bits))
                self.assertEqual(stages[-1], (sum(bits)%2,)*n)
                self.assertEqual(len(stages), n//2+1)
                flipped = list(bits)
                flipped[n//2] ^= 1
                self.assertEqual(stages[-2][0],list(wave(flipped))[-2][0])

    def test_symbol_law(self):
        self.assertEqual(Counter(symbol(x,y) for x,y in product(range(4),repeat=2)),
                         Counter({0:4,1:6,-1:6}))
        self.assertEqual(accuracy(8,3),F(1,2))
        self.assertEqual(accuracy(8,4),F(7,8))
        self.assertEqual(accuracy(8,7),F(511,512))

    def test_permutations_and_words(self):
        for n in range(1,9):
            states = set(range(-n,n+1))
            for c in (-1,0,1):
                self.assertEqual({step(s,c,n) for s in states},states)
            probs = Counter({0:F(1)})
            for t in range(1,n+1):
                new = Counter()
                for s,p in probs.items():
                    for c in (-1,0,1):
                        new[step(s,c,n)] += p*(F(3,8) if c else F(1,4))
                self.assertEqual(sorted(new.values()),sorted(masses(t)))
                probs = new
            for word in product((-1,0,1),repeat=n):
                s = expected = 0
                for c in word:
                    s = step(s,c,n)
                    expected = expected or c
                    self.assertEqual((s>0)-(s<0),expected)

    def test_first_two_writes_cannot_share_a_state(self):
        # On four states, one waiting and two distinct first-sign states
        # leave room for a second state of only one sign.
        for labels in product((-1,0,1),repeat=4):
            if labels[0] or labels[1:3] != (-1,1):
                continue
            possible = [any([labels[p[i]] for i in range(3)] == [c,-1,1]
                            for p in permutations(range(4))) for c in (-1,1)]
            self.assertFalse(all(possible))
