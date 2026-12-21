"""Exhaustively compare visible records in the two clock orientations."""
from collections import Counter
from itertools import permutations
from unittest import TestCase


def machine(p, n):
    inv = tuple(p.index(a) for a in range(len(p)))
    labels = {(a, 0) for a in p} | {(a, 1) for a in p if p[p[a]] != a}
    states = {(a, d, i) for a, d in labels for i in range(n+1)}

    def tick(s):
        a, d, i = s
        if i < n:
            return a, d, i+1
        return (inv if d else p)[a], d, 0

    def mirror(s):
        a, d, i = s
        d = 1-d if (a, 1) in labels else d
        if i:
            return a, d, n+1-i
        return (inv if d else p)[a], d, 0

    return states, tick, mirror


def read(s):
    return s[0] if s[2] else None


class MirrorProgram(TestCase):
    def test_all_short_permutations(self):
        for size in range(1, 6):
            for p in permutations(range(size)):
                long = {a for a in p if p[p[a]] != a}
                for n in range(1, 5):
                    states, tick, mirror = machine(p, n)
                    self.assertEqual(len(states), (size+len(long))*(n+1))
                    self.assertEqual({tick(s) for s in states}, states)
                    records = Counter()
                    for s in states:
                        self.assertEqual(mirror(mirror(s)), s)
                        self.assertEqual(tick(mirror(tick(s))), mirror(s))
                        self.assertEqual(read(mirror(s)), read(s))
                        self.assertEqual(s[1] != mirror(s)[1], s[0] in long)
                        word, t = [], s
                        for _ in range(2*n+3):
                            word.append(read(t))
                            t = tick(t)
                        records[tuple(word)] += 1
                    self.assertEqual(records, Counter({w[::-1]: k for w, k in records.items()}))
                    for a in p:
                        s = (a, 0, 0)
                        for _ in range(n):
                            s = tick(s)
                            self.assertEqual(read(s), a)
                        self.assertEqual(tick(s), (p[a], 0, 0))

    def test_direction_requires_asymmetric_preparation(self):
        states, tick, mirror = machine((1, 2, 0), 2)
        for weights in ((1, 1), (3, 1), (1, 0)):
            pairs = Counter()
            for s in states:
                if s[2] == 1:
                    pairs[read(s), read(tick(tick(tick(s))))] += weights[s[1]]
            self.assertEqual(pairs[0, 1]-pairs[1, 0], weights[0]-weights[1])
