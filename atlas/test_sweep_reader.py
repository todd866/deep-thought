"""Small finite checks for sweep clocks and common-support readers.

These are sanity checks for the accompanying paper argument.  They do not
replace the Markov-chain proof of the no-finite-reader claim.
"""
import unittest
from itertools import product
from fractions import Fraction
from functools import reduce
from operator import or_


def compose(a, b):
    return tuple(reduce(or_, (b[j] for j in range(len(b)) if a[i] >> j & 1), 0)
                 for i in range(len(a)))


def power(a, n):
    r = tuple(1 << i for i in range(len(a)))
    for _ in range(n):
        r = compose(r, a)
    return r


def closed_sets(m):
    n = len(m)
    for c in range(1, 1 << n):
        if all(m[i] & ~c == 0 for i in range(n) if c >> i & 1):
            yield c


def minimal_closed_sets(m):
    sets = tuple(closed_sets(m))
    return tuple(c for c in sets if not any(d != c and d & ~c == 0 for d in sets))


def pulse(t):
    return t * (t + 1) // 2


def decode_consecutive_pulses(first, second):
    gap = second - first
    j = gap - 1
    if first < 0 or j < 0 or first > pulse(j) or (j > 0 and first >= j):
        raise ValueError("pulses are not consecutive sweep markers")
    return pulse(j) - first


class SweepReader(unittest.TestCase):
    def test_relation_powers_have_idempotent_tail(self):
        for n in (2, 3):
            masks = range(1, 1 << n)
            for relation in product(masks, repeat=n):
                found = False
                for k in range(1, n * n + 3):
                    m = power(relation, k)
                    if compose(m, m) == m:
                        found = True
                        classes = minimal_closed_sets(m)
                        bottom = reduce(or_, classes, 0)
                        for i, row in enumerate(m):
                            self.assertTrue(row & bottom)
                            for c in classes:
                                if c >> i & 1:
                                    self.assertEqual(row, c)
                        break
                self.assertTrue(found, relation)

    def test_transient_leak(self):
        # Two laws with the same graph. State 0 leaks to a closed pair.
        for stay in (Fraction(2, 3), Fraction(1, 5)):
            x, y, z = map(Fraction, (1, 0, 0))
            for m in range(1, 32):
                x, y, z = (stay*x, (1-stay)*x/2+y/3+2*z/3,
                           (1-stay)*x/2+2*y/3+z/3)
                self.assertEqual(x, stay**m)
                self.assertEqual(x+y+z, 1)
                self.assertGreaterEqual(min(y,z), Fraction(1, 6)**2)

    def test_two_pulses_decode_absolute_sweep_age(self):
        for j in range(200):
            for first in range(max(1, j)):
                self.assertEqual(decode_consecutive_pulses(first, first+j+1),
                                 pulse(j)-first)
        with self.assertRaises(ValueError):
            decode_consecutive_pulses(5, 4)


if __name__ == "__main__":
    unittest.main()
