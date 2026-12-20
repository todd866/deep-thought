"""Exact witness for swapping root disagreement onto the leftmost deepest phase."""
from fractions import Fraction as Q
from unittest import TestCase

from atlas.test_balanced_torus import encode, squared

ONE = (Q(1), Q(0))
NEG = (Q(-1), Q(0))


def phase_sq(z, w):
    return (z[0] - w[0]) ** 2 + (z[1] - w[1]) ** 2


def input_sq(z, w):
    return sum(phase_sq(a, b) for a, b in zip(z, w, strict=True))


def swap_root_deepest(phases, depth):
    out = list(phases)
    out[0], out[depth - 1] = out[depth - 1], out[0]
    return out


def midpoint(vec_a, vec_b):
    return [(x + y) / 2 for x, y in zip(vec_a, vec_b, strict=True)]


def unit_reports(ea, eb, gap):
    step = [(a - b) / gap for a, b in zip(ea, eb, strict=True)]
    mid = midpoint(ea, eb)
    toward_a = [m + t for m, t in zip(mid, step, strict=True)]
    toward_b = [m - t for m, t in zip(mid, step, strict=True)]
    return toward_a, toward_b


def expected_probe(true_vec, other_vec, gap):
    p = (Q(1) + gap / 2) / 2
    reports = unit_reports(true_vec, other_vec, gap)
    return [p * a + (Q(1) - p) * b for a, b in zip(reports[0], reports[1], strict=True)]


class RootRoute(TestCase):
    def test_swap_root_to_leftmost_deepest(self):
        for depth in range(1, 11):
            k = 2**depth - 1
            n = k + 1
            low_sq = Q(4, n * n)
            high_sq = Q(4) * (Q(n - 1, n)) ** 2
            gap_low = Q(2, n)
            gap_high = Q(2) * (Q(n - 1, n))

            z = [ONE] * k
            w = list(z)
            w[0] = NEG

            ea, eb = encode(z), encode(w)
            self.assertEqual(input_sq(z, w), Q(4))
            self.assertEqual(squared(ea, eb), low_sq)

            zs = swap_root_deepest(z, depth)
            ws = swap_root_deepest(w, depth)
            self.assertEqual(input_sq(zs, ws), Q(4))
            eas, ebs = encode(zs), encode(ws)
            self.assertEqual(squared(eas, ebs), high_sq)

            for gap, vecs in ((gap_low, (ea, eb)), (gap_high, (eas, ebs))):
                toward_a, toward_b = unit_reports(*vecs, gap)
                self.assertEqual(squared(toward_a, toward_b), Q(4))
                self.assertEqual(expected_probe(vecs[0], vecs[1], gap), vecs[0])
                self.assertEqual(expected_probe(vecs[1], vecs[0], gap), vecs[1])

            self.assertEqual(swap_root_deepest(zs, depth), z)
            self.assertEqual(swap_root_deepest(ws, depth), w)
            self.assertEqual(squared(encode(z), encode(w)), low_sq)