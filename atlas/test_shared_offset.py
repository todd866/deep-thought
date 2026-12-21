"""Distinct adversarial output cosets when offsets form a linear subspace."""
from random import Random
from unittest import TestCase


def mask(n):
    return (1 << n) - 1


def linear_span(generators, n):
    gens = tuple(g & mask(n) for g in generators)
    out = {0}
    for bits in range(1, 1 << len(gens)):
        w = 0
        for i, g in enumerate(gens):
            if bits >> i & 1:
                w ^= g
        out.add(w)
    return out


def translate(S, a):
    return {a ^ s for s in S}


def sum_space(A, D):
    return {a ^ d for a in A for d in D}


def output_sets(A, D):
    return {frozenset(translate(D, a)) for a in A}


def identical_or_disjoint(sets):
    items = list(sets)
    for i, s in enumerate(items):
        for t in items[i + 1 :]:
            if s != t and s & t:
                return False
    return True


class SharedOffsetTest(TestCase):
    def test_subspace_cosets(self):
        rng = Random(0x5EED)
        for n in range(1, 7):
            for _ in range(40):
                ag = [rng.randrange(1 << n) for _ in range(rng.randrange(0, n + 1))]
                dg = [rng.randrange(1 << n) for _ in range(rng.randrange(0, n + 1))]
                A = linear_span(ag, n)
                D = linear_span(dg, n)
                sets = output_sets(A, D)
                ad = sum_space(A, D)
                self.assertEqual(len(sets), len(ad) // len(D))
                self.assertTrue(identical_or_disjoint(sets))
                for a in A:
                    self.assertIn(frozenset(translate(D, a)), sets)

    def test_shared_constant_offset(self):
        for n in range(1, 7):
            all_ones = mask(n)
            D = {0, all_ones}
            A = set(range(1 << n))
            sets = output_sets(A, D)
            self.assertEqual(len(sets), 1 << (n - 1))
            self.assertTrue(identical_or_disjoint(sets))
            self.assertEqual(len(sets), len(sum_space(A, D)) // len(D))
            classes = {min(w, w ^ all_ones) for w in A}
            self.assertEqual(len(classes), 1 << (n - 1))

    def test_fresh_whole_offset(self):
        for n in range(1, 7):
            whole = set(range(1 << n))
            sets = output_sets(whole, whole)
            self.assertEqual(len(sets), 1)
            self.assertEqual(sets.pop(), frozenset(whole))
            self.assertEqual(len(sum_space(whole, whole)) // len(whole), 1)

    def test_nonsubspace_partial_overlap(self):
        A = set(range(4))
        D = {0, 1, 3}
        sets = [set(s) for s in output_sets(A, D)]
        self.assertFalse(identical_or_disjoint(sets))
        s0, s2 = translate(D, 0), translate(D, 2)
        self.assertNotEqual(s0, s2)
        self.assertEqual(s0 & s2, {1, 3})
        self.assertNotEqual(len(output_sets(A, D)), len(sum_space(A, D)) // len(D))


    def test_adaptive_reader(self):
        # Logical state has two bits. Physical bit zero is the reference.
        def decode(x):
            return (x >> 1) ^ (3 if x & 1 else 0)
        gates = [(1,0,2,3), (0,2,1,3), (2,1,0,3)]
        for x in range(8):
            for wanted in range(8):
                y, logical, past = x, decode(x), 0
                for k, gate in enumerate(gates):
                    logical = gate[logical]
                    i = past % 3
                    base = (gate[decode(y)] << 1) ^ (7 if y & 1 else 0)
                    flip = ((base >> i) ^ (wanted >> k)) & 1
                    y = base ^ (7 if flip else 0)
                    seen = (y >> i) & 1
                    past = 2*past + seen
                    self.assertEqual(seen, (wanted >> k) & 1)
                    self.assertEqual(decode(y), logical)
