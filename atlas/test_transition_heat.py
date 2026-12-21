"""Finite Gibbs examples. The low bit encodes memory and the high bit the bath."""
import math
import unittest
from itertools import permutations, product

LN3 = math.log(3)
STATES = range(4)
P = (3/8, 3/8, 1/8, 1/8)


def deficit(dist):
    return sum(x * math.log(x * len(dist)) for x in dist if x)


def kl(q, p):
    return sum(x * math.log(x / y) for x, y in zip(q, p) if x)


def joint_law(maps):
    q, errors = [0.]*4, [0.]*4
    for a, b, start in product(range(2), range(2), STATES):
        mid = maps[a][start]
        end = maps[b][mid]
        # The next sensor reading cancels in the XOR of the guess and truth.
        e = (a ^ (mid & 1)) * 2 + (b ^ (end & 1))
        q[end] += P[start]/4
        errors[e] += P[start]/4
    return q, errors


class TransitionHeat(unittest.TestCase):
    def test_exhaustive(self):
        restore = positive = hidden = 0
        for maps in product(permutations(STATES), repeat=2):
            q, e = joint_law(maps)
            self.assertEqual(sum(q), 1)
            self.assertEqual(sum(e), 1)
            if q[0]+q[2] != 0.5:
                continue
            restore += 1
            a = (e[0]+e[1], e[2]+e[3])
            b = (e[0]+e[2], e[1]+e[3])
            gain = deficit(e)
            heat = LN3 * (q[2]+q[3]-0.25)
            self.assertLessEqual(deficit(a)+deficit(b), gain+1e-12)
            self.assertLessEqual(gain+kl(q, P), heat+1e-12)
            if gain > 1e-12:
                self.assertLess(gain, heat)
                positive += 1
                hidden += a[0] == b[0] == 0.5
        self.assertEqual((restore, positive, hidden), (252, 104, 20))

    def test_swap(self):
        q = [0.]*4
        errors = [0.]*2
        for a, s in product((0, 1), STATES):
            m, z = s & 1, s >> 1
            t = (m << 1) | (a ^ z)
            q[t] += P[s]/2
            errors[a ^ (t & 1)] += P[s]/2
        self.assertEqual(q, [0.25]*4)
        self.assertEqual(errors, [0.75, 0.25])
        self.assertAlmostEqual(deficit(errors)+kl(q, P), LN3/4)

    def test_parity_device(self):
        for n in range(2, 8):
            size = 2**n
            mask = size-1
            errors = [0.]*size
            joint = set()
            for m, z, x in product(range(size//2), range(2), range(size)):
                tape = m | ((z ^ (m.bit_count() & 1)) << (n-1))
                err = 0
                for i in reversed(range(n)):
                    a = (x >> i) & 1
                    tape = ((tape << 1) & mask) | ((tape >> (n-1)) ^ a)
                    err = (err << 1) | ((tape & 1) ^ a)
                self.assertEqual(tape, x ^ err)
                self.assertEqual(err.bit_count() & 1, z)
                joint.add((tape, err))
                errors[err] += (0.75, 0.25)[z] * 2 / size**2
            self.assertEqual(len(joint), size**2)
            self.assertAlmostEqual(deficit(errors), deficit((0.75, 0.25)))
            for i in range(n):
                for e in range(size):
                    self.assertEqual(errors[e]+errors[e ^ (1 << i)], 2/size)
