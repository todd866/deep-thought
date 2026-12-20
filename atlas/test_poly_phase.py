"""Numerical and exact checks for the polynomial phase construction."""
import cmath
from fractions import Fraction
from itertools import combinations, product
import math
import unittest


def eval_poly(coeffs, x):
    total = 0
    for c in reversed(coeffs):
        total = total * x + c
    return total


def poly_from_roots(roots, lead=1):
    coeffs = [lead]
    for r in roots:
        nxt = [0] * (len(coeffs) + 1)
        for i, c in enumerate(coeffs):
            nxt[i] -= c * r
            nxt[i + 1] += c
        coeffs = nxt
    return tuple(coeffs)


def poly_values_and_scale(n, k, coeffs):
    if not (isinstance(n, int) and isinstance(k, int) and n > k >= 0):
        raise ValueError("require integers n > k >= 0")
    coeffs = tuple(coeffs)
    if not any(c != 0 for c in coeffs):
        raise ValueError("polynomial must be nonzero")
    if any(c != 0 for c in coeffs[k + 1:]):
        raise ValueError("polynomial degree must be at most k")
    if all(isinstance(c, (int, Fraction)) for c in coeffs):
        coeffs = tuple(Fraction(c) for c in coeffs)
    values = [eval_poly(coeffs, i) for i in range(n)]
    scale = sorted(abs(v) for v in values)[k]
    if scale <= 0:
        raise AssertionError("(k+1)th smallest absolute evaluation must be positive")
    return values, scale


def poly_scores(n, k, coeffs):
    values, scale = poly_values_and_scale(n, k, coeffs)
    exact = isinstance(scale, Fraction)
    one = Fraction(1) if exact else 1.0
    neg_one = Fraction(-1) if exact else -1.0
    return [max(neg_one, min(one, v / scale)) for v in values]


def poly_phases(n, k, coeffs):
    return [cmath.exp(1j * math.pi * float(s) / 2) for s in poly_scores(n, k, coeffs)]


def sample_float_polys(k):
    """Deterministic nonzero float coefficient vectors of degree at most k."""
    vectors = []
    for j in range(k + 1):
        basis = [0.0] * (k + 1)
        basis[j] = 1.0
        vectors.append(tuple(basis))
    for seed in range(1, 13):
        vec = tuple(
            math.sin(seed * (j + 1) * 1.17 + 0.31 * j) / (1 + j * j)
            for j in range(k + 1)
        )
        if any(c != 0.0 for c in vec):
            vectors.append(vec)
    return vectors


class PolyPhaseTest(unittest.TestCase):
    def assert_valid_pair(self, n, k, coeffs, exact=False):
        neg = tuple(-c for c in coeffs)
        _, scale_pos = poly_values_and_scale(n, k, coeffs)
        _, scale_neg = poly_values_and_scale(n, k, neg)
        self.assertGreater(scale_pos, 0)
        if exact:
            self.assertEqual(scale_pos, scale_neg)
        else:
            self.assertAlmostEqual(scale_pos, scale_neg, places=12)

        scores_pos = poly_scores(n, k, coeffs)
        scores_neg = poly_scores(n, k, neg)
        phases_pos = poly_phases(n, k, coeffs)
        phases_neg = poly_phases(n, k, neg)

        self.assertEqual(len(scores_pos), n)
        self.assertEqual(len(phases_pos), n)

        saturated = 0
        half_turns = 0
        for sp, sn, zp, zn in zip(scores_pos, scores_neg, phases_pos, phases_neg):
            self.assertLessEqual(abs(sp), 1)
            self.assertAlmostEqual(abs(zp), 1.0, places=12)
            self.assertAlmostEqual(abs(zn), 1.0, places=12)

            # Sign symmetry on scores and conjugate symmetry on phases.
            if exact:
                self.assertEqual(sn, -sp)
            else:
                self.assertAlmostEqual(sn, -sp, places=12)
            self.assertAlmostEqual(zn.real, zp.real, places=12)
            self.assertAlmostEqual(zn.imag, -zp.imag, places=12)

            # Equal non-negative cosines.
            expected_cos = math.cos(math.pi * float(sp) / 2)
            self.assertGreaterEqual(zp.real, -1e-15)
            self.assertAlmostEqual(zp.real, expected_cos, places=12)
            self.assertAlmostEqual(zn.real, expected_cos, places=12)

            if abs(sp) == 1:
                saturated += 1
                self.assertAlmostEqual(zp.real, 0.0, places=12)
                self.assertAlmostEqual(zn.real, 0.0, places=12)
                self.assertAlmostEqual(zp.imag, float(sp), places=12)
                self.assertAlmostEqual(zn.imag, -float(sp), places=12)
                self.assertAlmostEqual(zp, -zn, places=12)
            if abs(zp + zn) < 1e-12:
                half_turns += 1

        self.assertGreaterEqual(saturated, n - k)
        self.assertGreaterEqual(half_turns, n - k)
        return scores_pos, phases_pos, phases_neg

    def test_sign_symmetry(self):
        for k in range(6):
            for n in (k + 1, k + 2, k + 5):
                for coeffs in sample_float_polys(k):
                    self.assert_valid_pair(n, k, coeffs, exact=False)
                    scaled = tuple(3.75 * c for c in coeffs)
                    for a, b in zip(poly_scores(n, k, coeffs), poly_scores(n, k, scaled)):
                        self.assertAlmostEqual(a, b, places=12)

        # Exact rational sign symmetry and positive scale invariance.
        for k in range(4):
            n = k + 4
            coeffs = tuple(Fraction((-1) ** j * (j + 1), j + 2) for j in range(k + 1))
            self.assert_valid_pair(n, k, coeffs, exact=True)
            scaled = tuple(Fraction(7, 3) * c for c in coeffs)
            self.assertEqual(poly_scores(n, k, coeffs), poly_scores(n, k, scaled))

    def test_at_least_n_minus_k_saturated(self):
        # Exhaustive small integer grids for n > k >= 0.
        for k, bound in ((0, 2), (1, 2), (2, 2), (3, 1)):
            for n in (k + 1, k + 2, k + 4):
                for coeffs in product(range(-bound, bound + 1), repeat=k + 1):
                    if not any(coeffs):
                        continue
                    self.assert_valid_pair(n, k, coeffs, exact=True)

        # k = 0: every nonzero constant saturates all n coordinates.
        for n in (1, 2, 5, 11):
            for c in (Fraction(1, 7), Fraction(-9, 2), 4.5, -0.01):
                scores, zp, zn = self.assert_valid_pair(
                    n, 0, (c,), exact=isinstance(c, Fraction)
                )
                expected = 1 if c > 0 else -1
                self.assertEqual([float(s) for s in scores], [float(expected)] * n)
                self.assertEqual(sum(abs(u + v) < 1e-12 for u, v in zip(zp, zn)), n)

        # Ties at the (k+1)th smallest absolute value and repeated roots can
        # saturate strictly more than n - k coordinates.
        # p(x) = x - 3/2 on 0..3 has |p| = [3/2, 1/2, 1/2, 3/2]; k=1 => scale=1/2.
        scores, _, _ = self.assert_valid_pair(
            4, 1, (Fraction(-3, 2), Fraction(1)), exact=True
        )
        self.assertEqual(scores, [Fraction(-1), Fraction(-1), Fraction(1), Fraction(1)])

        # Repeated root p(x) = (x - 1)^2 on 0..4 with k=2 saturates 4 > 5 - 2 = 3.
        scores, _, _ = self.assert_valid_pair(5, 2, poly_from_roots((1, 1)), exact=True)
        self.assertEqual(
            scores, [Fraction(1), Fraction(0), Fraction(1), Fraction(1), Fraction(1)]
        )

    def test_exact_k_roots_cases(self):
        # Exhaustive subsets of k distinct integer roots in 0..n-1 for small n.
        for n in range(1, 9):
            for k in range(n):
                for roots in combinations(range(n), k):
                    for lead in (1, -1, Fraction(3, 5), Fraction(-7, 2)):
                        coeffs = poly_from_roots(roots, lead=lead)
                        scores, zp, zn = self.assert_valid_pair(n, k, coeffs, exact=True)
                        root_set = set(roots)
                        saturated = 0
                        for i, (s, u, v) in enumerate(zip(scores, zp, zn)):
                            if i in root_set:
                                self.assertEqual(s, 0)
                                self.assertAlmostEqual(u, 1 + 0j, places=12)
                                self.assertAlmostEqual(v, 1 + 0j, places=12)
                            else:
                                saturated += 1
                                expected_sign = 1 if eval_poly(coeffs, i) > 0 else -1
                                self.assertEqual(s, expected_sign)
                                self.assertAlmostEqual(u, 1j * expected_sign, places=12)
                                self.assertAlmostEqual(v, -1j * expected_sign, places=12)
                        self.assertEqual(saturated, n - k)

        # Larger (n, k) root placements: prefix, suffix, and alternating.
        large_cases = [
            (14, 5, (0, 1, 2, 3, 4)),
            (14, 5, (9, 10, 11, 12, 13)),
            (14, 5, (1, 3, 6, 9, 12)),
            (16, 6, (0, 2, 5, 8, 11, 15)),
        ]
        for n, k, roots in large_cases:
            coeffs = poly_from_roots(roots, lead=Fraction(-2, 3))
            scores, _, _ = self.assert_valid_pair(n, k, coeffs, exact=True)
            self.assertEqual(sum(abs(s) == 1 for s in scores), n - k)
            self.assertEqual([i for i, s in enumerate(scores) if s == 0], list(roots))

        # Slightly shifted roots keep exact n - k saturated while producing
        # k strictly interior nonzero scores in (-1, 1) \ {0}.
        roots = (1, 3, 5)
        shifted = tuple(Fraction(r) + Fraction(1, 100) for r in roots)
        coeffs = poly_from_roots(shifted)
        scores, zp, zn = self.assert_valid_pair(8, 3, coeffs, exact=True)
        self.assertEqual(sum(abs(s) == 1 for s in scores), 5)
        for i in range(8):
            if i in roots:
                self.assertGreater(abs(scores[i]), 0)
                self.assertLess(abs(scores[i]), 1)
                self.assertGreater(zp[i].real, 0)
                self.assertLess(zp[i].real, 1)
                self.assertAlmostEqual(zp[i].real, zn[i].real, places=12)
                self.assertAlmostEqual(zp[i].imag, -zn[i].imag, places=12)
                self.assertNotAlmostEqual(zp[i], zn[i], places=6)
                self.assertNotAlmostEqual(zp[i], -zn[i], places=6)
            else:
                self.assertEqual(abs(scores[i]), 1)

    def test_equal_cosines(self):
        # Strictly interior nonzero cosines (no real roots at all: p(x) = x^2 + 1).
        scores, zp, zn = self.assert_valid_pair(6, 2, (1, 0, 1), exact=True)
        # values = [1, 2, 5, 10, 17, 26], scale = 5, scores = [1/5, 2/5, 1, 1, 1, 1]
        self.assertEqual(
            scores,
            [Fraction(1, 5), Fraction(2, 5), Fraction(1), Fraction(1), Fraction(1), Fraction(1)],
        )
        for i, (u, v) in enumerate(zip(zp, zn)):
            self.assertAlmostEqual(u.real, v.real, places=12)
            self.assertAlmostEqual(u.imag, -v.imag, places=12)
            if i < 2:
                self.assertGreater(u.real, 0.5)
                self.assertLess(u.real, 1.0)
            else:
                self.assertAlmostEqual(u.real, 0.0, places=12)

        # Higher-degree float family: every coordinate matches cosine under negation.
        for k in (1, 2, 3, 4, 6):
            n = k + 6
            for coeffs in sample_float_polys(k):
                _, zp, zn = self.assert_valid_pair(n, k, coeffs, exact=False)
                for u, v in zip(zp, zn):
                    self.assertAlmostEqual(u.real, v.real, places=12)

    def test_continuity_across_tie(self):
        # Crossing a tie in the (k+1)th smallest |p(i)| changes scores and phases continuously.
        base_scores = poly_scores(4, 1, (-1.5, 1.0))
        base_phases = poly_phases(4, 1, (-1.5, 1.0))
        for eps in (-1e-4, 1e-4):
            pert = (-1.5 - eps, 1.0)
            self.assert_valid_pair(4, 1, pert, exact=False)
            for s0, s1 in zip(base_scores, poly_scores(4, 1, pert)):
                self.assertLess(abs(s1 - s0), 1e-3)
            for z0, z1 in zip(base_phases, poly_phases(4, 1, pert)):
                self.assertLess(abs(z1 - z0), 2e-3)

    def test_1024_phases(self):
        scores = poly_scores(1024, 24, poly_from_roots(range(24)))
        self.assertEqual(scores, [0] * 24 + [1] * 1000)

    def test_invalid_inputs(self):
        with self.assertRaises(ValueError):
            poly_scores(3, 3, (1, 0, 0, 0))
        with self.assertRaises(ValueError):
            poly_scores(2, 3, (1,))
        with self.assertRaises(ValueError):
            poly_scores(2, -1, (1,))
        with self.assertRaises(ValueError):
            poly_scores(4, 2, (0, 0, 0))
        with self.assertRaises(ValueError):
            poly_scores(5, 2, (0, 0, 0, 1))


if __name__ == "__main__":
    unittest.main()
