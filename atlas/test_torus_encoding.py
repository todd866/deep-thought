"""Exact Fraction roundtrip checks for recursive torus phase encoding."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt
from unittest import TestCase


def pos_sqrt(q):
    if q < 0:
        raise ValueError("negative radicand")
    if q == 0:
        return Q(0)
    num, den = q.numerator, q.denominator
    sn, sd = isqrt(num), isqrt(den)
    if sn * sn != num or sd * sd != den:
        raise ValueError(f"non-square {q}")
    return Q(sn, sd)


def encode_phases(phases):
    if not phases:
        return (Q(0),)
    x, y = phases[0]
    a, *rest = encode_phases(phases[1:])
    return ((Q(2) + a) * x / 3, (Q(2) + a) * y / 3, *rest)


def encode_phases_no_shift(phases):
    if not phases:
        return (Q(0),)
    x, y = phases[0]
    a, *rest = encode_phases_no_shift(phases[1:])
    return (a * x / 3, a * y / 3, *rest)


def decode_phases(enc):
    if enc == (Q(0),):
        return []
    e0, e1, *rest = enc
    scale = Q(3) * pos_sqrt(e0 * e0 + e1 * e1)
    head = (Q(3) * e0 / scale, Q(3) * e1 / scale)
    a = scale - Q(2)
    tail_enc = (a,) + tuple(rest)
    return [head] + decode_phases(tail_enc)


def rational_circle(t):
    t = Q(t)
    den = 1 + t * t
    return (1 - t * t) / den, 2 * t / den


class TorusEncoding(TestCase):
    def test_roundtrips(self):
        phases = tuple(rational_circle(t) for t in (0, 1, -1, Q(1, 2)))
        for k in range(1, 6):
            seen = set()
            for z in product(phases, repeat=k):
                enc = encode_phases(z)
                self.assertEqual(len(enc), k + 1)
                self.assertTrue(all(abs(x) <= 1 for x in enc))
                self.assertEqual(decode_phases(enc), list(z))
                seen.add(enc)
                hidden = [2 + x for x in enc]
                cost = sum(hidden) / (6 * (len(hidden) + 1))
                ordinary = 1 - cost
                self.assertTrue(all(x > 0 for x in hidden))
                self.assertGreater(ordinary, 0)
                self.assertEqual(ordinary + cost, 1)
            self.assertEqual(len(seen), 4**k)

    def test_zero_radius_without_shift(self):
        p, q = rational_circle(0), rational_circle(1)
        self.assertEqual(encode_phases_no_shift([p]), encode_phases_no_shift([q]))
        self.assertNotEqual(encode_phases([p]), encode_phases([q]))

    def test_innermost_phase_sensitivity(self):
        for k in range(1, 21):
            prefix = [(Q(1), Q(0))] * (k - 1)
            a = encode_phases(prefix + [(Q(1), Q(0))])
            b = encode_phases(prefix + [(Q(-1), Q(0))])
            self.assertEqual(a[1:], b[1:])
            self.assertEqual(a[0] - b[0], Q(4, 3**k))
