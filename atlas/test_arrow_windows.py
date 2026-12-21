"""Reversible lag-window records and their symmetry under bit reversal.

A state is a length-(n+1) word (a, t) with |t| = n. One step shifts t left and
appends a XOR g(t). The arrow law sets g(t) = 1 exactly when t is not below
reverse(t) in lex order on the suffix coordinates.
"""
from itertools import product
import unittest


def advance(word, g):
    return word[1:] + (word[0] ^ g(word[1:]),)


def record(state, length, g):
    cur = state
    out = []
    for _ in range(length):
        out.append(cur[0])
        cur = advance(cur, g)
    return tuple(out)


def reverse_word(word):
    return word[::-1]


def arrow_g(suffix):
    rev = suffix[::-1]
    for left, right in zip(suffix, rev):
        if left != right:
            return left > right
    return True


def word_set(n, k, g):
    length = n + 1 + k
    states = product((0, 1), repeat=n + 1)
    return {record(state, length, g) for state in states}


def intersection_size(words):
    return sum(1 for word in words if reverse_word(word) in words)


def expected_intersection(n, k):
    if k == 0:
        return 2 ** (n + 1)
    if k == 1:
        return 2 ** ((n + 1) // 2 + 1)
    if k == 2:
        return 2 if n % 2 == 0 else 4
    return 0


def g_from_table(n, bits):
    def g(suffix):
        index = sum(bit << i for i, bit in enumerate(suffix))
        return (bits >> index) & 1

    return g


def lower_bounds(n):
    return expected_intersection(n, 1), expected_intersection(n, 2)


class ArrowWindows(unittest.TestCase):
    def test_arrow_intersections(self):
        for n in range(2, 9):
            for k in range(4):
                words = word_set(n, k, arrow_g)
                want = expected_intersection(n, k)
                self.assertEqual(intersection_size(words), want, (n, k))

    def test_all_g_respect_lower_bounds(self):
        for n in (2, 3):
            want_one, want_two = lower_bounds(n)
            for bits in range(2 ** (2**n)):
                g = g_from_table(n, bits)
                self.assertGreaterEqual(
                    intersection_size(word_set(n, 1, g)), want_one)
                self.assertGreaterEqual(
                    intersection_size(word_set(n, 2, g)), want_two)

    def test_constant_g_never_distinguishes(self):
        full = lambda n: 2 ** (n + 1)
        for n in (2, 3):
            for value in (0, 1):
                g = lambda suffix, value=value: value
                for k in range(4):
                    words = word_set(n, k, g)
                    self.assertEqual(intersection_size(words), full(n), (n, k, value))


if __name__ == "__main__":
    unittest.main()