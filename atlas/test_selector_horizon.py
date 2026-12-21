"""Build two stationary permutations with the longest possible delayed distinction."""
from collections import Counter
from fractions import Fraction
from itertools import product
from unittest import TestCase


def pair_member(t, s, longer):
    # Scale all probabilities by (s+2)^t. States on the new ring have weight u.
    n = t+s
    length = n+int(longer)
    jump, read, weights = {}, {}, {}
    for w in product(range(2), repeat=t):
        if sum(w) >= 2:
            jump[w], read[w], weights[w] = w[1:]+w[:1], w[0], (s+1)**w.count(0)
    for i in range(length):
        jump[i], read[i], weights[i] = (i+1)%length, int(i == 0), (s+1)**(t-1)
    if not longer:
        jump[-1], read[-1], weights[-1] = -1, 0, (s+1)**(t-1)
    return jump, read, weights


def distribution(model, length):
    jump, read, weights = model
    result = Counter()
    for state, value in weights.items():
        key = 0
        for _ in range(length):
            key = 2*key+read[state]
            state = jump[state]
        result[key] += value
    return result


def noise(dist, n):
    v = [dist[j] for j in range(2**n)]
    for i in range(n):
        bit = 1 << i
        for j in range(len(v)):
            if not j & bit:
                v[j+bit] = v[j] + 2*v[j+bit]
    return v


class TestHorizon(TestCase):
    def test_sharp(self):
        for t in range(1, 7):
            for s in range(6):
                n = t+s
                pair = [pair_member(t,s,l) for l in (False,True)]
                for model in pair:
                    F, read, P = model
                    self.assertEqual(len(P), 2**t+s)
                    self.assertEqual({F[x]:p for x,p in P.items()}, P)
                    self.assertEqual(sum(P.values()), (s+2)**t)
                    self.assertEqual(distribution(model,t),
                                     {i:(s+1)**(t-i.bit_count()) for i in range(2**t)})
                    for j in range(t,n+1):
                        self.assertEqual(len(distribution(model,j)), 2**t+j-t)
                self.assertEqual(*[distribution(m,n) for m in pair])
                a,b = [noise(distribution(m,n+1),n+1) for m in pair]
                tv = Fraction(sum(abs(x-y) for x,y in zip(a,b)),2*sum(a))
                self.assertEqual(tv, Fraction((s+1)**(t-1),2*(s+2)**t))
