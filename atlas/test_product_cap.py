"""Exact Fraction checks for separable product-cap realizations over binary words."""
from fractions import Fraction as Q
import unittest

MARGIN = Q(1)
PEAK = Q(2)
LOWERED_PEAK = PEAK - Q(1, 100)


def dot(a, b):
    return sum((x * y for x, y in zip(a, b)), Q(0))


def product_cap_params(n):
    """Return (d, m, r) for n binary questions under the product-cap bound."""
    d = n // 2 + 1
    m = d - 1
    r = n - m
    return d, m, r


def question_vectors(n):
    """Build direct axes u and squared-correction masks a_sq in Q^d.

    Dedicated questions 0..m-1 use axes 0..m-1 with zero correction mask.
    Shared questions m..n-1 use the last axis d-1 with unit mask e_j (j = i - m).
    """
    d, m, _ = product_cap_params(n)
    u = [
        [Q(1 if k == i else 0) for k in range(d)]
        if i < m
        else [Q(0)] * (d - 1) + [Q(1)]
        for i in range(n)
    ]
    a_sq = [
        [Q(0)] * d
        if i < m
        else [Q(1 if k == i - m else 0) for k in range(d)]
        for i in range(n)
    ]
    return u, a_sq


def state_vectors(n, word, peak=PEAK, margin=MARGIN):
    """Build direct state vector v and squared state powers b_sq in Q^d.

    Dedicated coordinates 0..m-1 carry +/-margin; the last axis carries +margin.
    State powers carry peak on shared no-bits and 0 otherwise, padded to length d.
    """
    d, m, r = product_cap_params(n)
    v = [margin if ((word >> c) & 1) else -margin for c in range(m)] + [margin]
    b_sq = [
        Q(0) if ((word >> (m + j)) & 1) else peak for j in range(r)
    ] + [Q(0)] * (d - r)
    return v, b_sq


class ProductCapTest(unittest.TestCase):
    def test_exhaustive_words_margin_one_and_peak_two(self):
        total_words = 0
        for n in range(1, 10):
            d, m, r = product_cap_params(n)
            self.assertEqual(d, n // 2 + 1)
            self.assertEqual(m, d - 1)
            self.assertEqual(r, n - m)
            self.assertEqual(m + r, n)
            self.assertGreaterEqual(r, 1)
            self.assertLessEqual(r, d)
            self.assertGreaterEqual(2 * d, n + 1)
            self.assertLess(2 * (d - 1), n + 1)

            u, a_sq = question_vectors(n)
            self.assertEqual(len(u), n)
            self.assertEqual(len(a_sq), n)
            for i in range(n):
                self.assertEqual(len(u[i]), d)
                self.assertEqual(len(a_sq[i]), d)
                if i < m:
                    self.assertEqual(a_sq[i], [Q(0)] * d)
                else:
                    j = i - m
                    self.assertEqual(
                        a_sq[i], [Q(1 if k == j else 0) for k in range(d)]
                    )

            num_words = 1 << n
            total_words += num_words
            max_corr_sq = Q(0)
            max_state_power = Q(0)
            max_component_sq = Q(0)

            for word in range(num_words):
                v, b_sq = state_vectors(n, word, peak=PEAK, margin=MARGIN)
                self.assertEqual(len(v), d)
                self.assertEqual(len(b_sq), d)
                self.assertEqual(b_sq[r:], [Q(0)] * (d - r))

                word_peak = max(b_sq)
                if word_peak > max_state_power:
                    max_state_power = word_peak

                for i in range(n):
                    yes = bool((word >> i) & 1)
                    target = MARGIN if yes else -MARGIN
                    direct = dot(u[i], v)
                    if i < m:
                        self.assertEqual(direct, target)
                    else:
                        self.assertEqual(direct, MARGIN)

                    comp_sq = [x * y for x, y in zip(a_sq[i], b_sq)]
                    for val in comp_sq:
                        self.assertGreaterEqual(val, Q(0))
                        if val > max_component_sq:
                            max_component_sq = val

                    corr_sq = dot(a_sq[i], b_sq)
                    self.assertEqual(corr_sq, sum(comp_sq, Q(0)))
                    self.assertGreaterEqual(corr_sq, Q(0))
                    self.assertLessEqual(corr_sq, PEAK)
                    if corr_sq > max_corr_sq:
                        max_corr_sq = corr_sq

                    score = direct - corr_sq
                    self.assertEqual(score, target)
                    if yes:
                        self.assertGreater(score, Q(0))
                        self.assertGreaterEqual(score, MARGIN)
                    else:
                        self.assertLess(score, Q(0))
                        self.assertLessEqual(score, -MARGIN)
                    self.assertEqual(target * score, MARGIN)

            self.assertEqual(max_corr_sq, PEAK)
            self.assertEqual(max_state_power, PEAK)
            self.assertEqual(max_component_sq, PEAK)

        self.assertEqual(total_words, 1022)

    def test_lowering_peak_misses_margin(self):
        self.assertEqual(LOWERED_PEAK, Q(199, 100))
        expected_shortfall = MARGIN - Q(1, 100)
        self.assertEqual(expected_shortfall, Q(99, 100))

        for n in range(1, 10):
            d, m, r = product_cap_params(n)
            u, a_sq = question_vectors(n)
            num_words = 1 << n

            missed_pairs = 0
            missed_words = 0
            min_signed_margin = None
            max_corr_sq = Q(0)

            for word in range(num_words):
                v, b_sq = state_vectors(n, word, peak=LOWERED_PEAK, margin=MARGIN)
                self.assertEqual(len(b_sq), d)
                word_missed = False

                for i in range(n):
                    yes = bool((word >> i) & 1)
                    target = MARGIN if yes else -MARGIN
                    direct = dot(u[i], v)
                    corr_sq = dot(a_sq[i], b_sq)
                    if corr_sq > max_corr_sq:
                        max_corr_sq = corr_sq

                    score = direct - corr_sq
                    signed_margin = target * score
                    self.assertGreater(signed_margin, Q(0))

                    if min_signed_margin is None or signed_margin < min_signed_margin:
                        min_signed_margin = signed_margin

                    if i >= m and not yes:
                        self.assertEqual(score, -expected_shortfall)
                        self.assertEqual(signed_margin, expected_shortfall)
                        self.assertLess(signed_margin, MARGIN)
                        missed_pairs += 1
                        word_missed = True
                    else:
                        self.assertEqual(score, target)
                        self.assertEqual(signed_margin, MARGIN)

                if word_missed:
                    missed_words += 1

            self.assertEqual(max_corr_sq, LOWERED_PEAK)
            self.assertEqual(min_signed_margin, expected_shortfall)
            self.assertLess(min_signed_margin, MARGIN)
            self.assertEqual(missed_pairs, r * (1 << (n - 1)))
            self.assertEqual(missed_words, num_words - (1 << m))
            self.assertGreater(missed_pairs, 0)
            self.assertGreater(missed_words, 0)

    def test_thousand_questions_arithmetic_threshold(self):
        n = 1000
        d, m, r = product_cap_params(n)
        self.assertEqual(d, 501)
        self.assertEqual(m, 500)
        self.assertEqual(r, 500)
        self.assertEqual(m + r, n)
        self.assertLess(d, n)
        self.assertLessEqual(r, d)
        self.assertEqual(d - r, 1)

        # Sharpness of 2*d >= n + 1: 500 fails, 501 is the least admissible dimension.
        self.assertEqual(2 * (d - 1), 1000)
        self.assertLess(2 * (d - 1), n + 1)
        self.assertEqual(2 * d, 1002)
        self.assertGreaterEqual(2 * d, n + 1)
        least_d = min(cand for cand in range(1, n + 1) if 2 * cand >= n + 1)
        self.assertEqual(least_d, 501)

        # Exact margin and peak arithmetic for dedicated and shared questions.
        self.assertEqual(MARGIN - Q(0), MARGIN)
        self.assertEqual(-MARGIN - Q(0), -MARGIN)
        self.assertEqual(MARGIN - PEAK, -MARGIN)
        self.assertEqual(MARGIN - LOWERED_PEAK, -Q(99, 100))
        self.assertGreater(MARGIN - LOWERED_PEAK, -MARGIN)

        # Spot-check representative 1000-bit words in d = 501 dimensions.
        all_yes = (1 << n) - 1
        all_no = 0
        probe_questions = (0, m - 1, m, n - 1)
        probe_words = (
            all_no,
            all_yes,
            all_yes ^ (1 << 0),
            all_yes ^ (1 << (m - 1)),
            all_yes ^ (1 << m),
            all_yes ^ (1 << (n - 1)),
        )
        for word in probe_words:
            v, b_sq = state_vectors(n, word, peak=PEAK, margin=MARGIN)
            v_low, b_sq_low = state_vectors(n, word, peak=LOWERED_PEAK, margin=MARGIN)
            self.assertEqual(len(v), 501)
            self.assertEqual(len(b_sq), 501)
            self.assertEqual(v, v_low)
            self.assertEqual(b_sq[-1], Q(0))
            self.assertEqual(b_sq_low[-1], Q(0))

            for i in probe_questions:
                yes = bool((word >> i) & 1)
                target = MARGIN if yes else -MARGIN
                u_i = (
                    [Q(1 if k == i else 0) for k in range(d)]
                    if i < m
                    else [Q(0)] * (d - 1) + [Q(1)]
                )
                a_sq_i = (
                    [Q(0)] * d
                    if i < m
                    else [Q(1 if k == i - m else 0) for k in range(d)]
                )

                direct = dot(u_i, v)
                corr_sq = dot(a_sq_i, b_sq)
                score = direct - corr_sq
                self.assertEqual(score, target)
                self.assertEqual(target * score, MARGIN)

                score_low = direct - dot(a_sq_i, b_sq_low)
                if i >= m and not yes:
                    self.assertEqual(score_low, -Q(99, 100))
                    self.assertLess(target * score_low, MARGIN)
                else:
                    self.assertEqual(score_low, target)


if __name__ == "__main__":
    unittest.main()
