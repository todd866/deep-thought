"""Exact Fraction checks for direct and correction feature ranks on binary words."""
from fractions import Fraction as Q
import unittest


def dot(a, b):
    return sum((x * y for x, y in zip(a, b)), Q(0))


def independent_row_indices(rows):
    """Return exact linearly independent pivot row indices over Q."""
    basis = {}
    selected = []
    for idx, row in enumerate(rows):
        vec = [Q(x) for x in row]
        while True:
            piv = next((c for c, val in enumerate(vec) if val != 0), None)
            if piv is None:
                break
            if piv in basis:
                factor = vec[piv]
                b = basis[piv]
                for c in range(piv, len(vec)):
                    if b[c] != 0:
                        vec[c] -= factor * b[c]
            else:
                inv = Q(1) / vec[piv]
                basis[piv] = [val * inv if c >= piv else Q(0) for c, val in enumerate(vec)]
                selected.append(idx)
                break
    return selected


def rational_rank(rows):
    return len(independent_row_indices(rows))


def build_feature_tables(n, d):
    """Construct direct, correction, and net score tables over all 2^n binary words.

    Questions 0..d-2 are dedicated: direct +/-1, correction 0.
    Remaining r = n - d + 1 questions d-1..n-1 share one direct direction:
    direct 1, correction 0 on yes and 2 on no.
    """
    num_words = 1 << n
    direct = []
    correction = []
    scores = []
    for i in range(n):
        d_row = []
        c_row = []
        s_row = []
        for word in range(num_words):
            yes = bool((word >> i) & 1)
            if i < d - 1:
                d_val = Q(1) if yes else Q(-1)
                c_val = Q(0)
            else:
                d_val = Q(1)
                c_val = Q(0) if yes else Q(2)
            d_row.append(d_val)
            c_row.append(c_val)
            s_row.append(d_val - c_val)
        direct.append(d_row)
        correction.append(c_row)
        scores.append(s_row)
    return direct, correction, scores


class CorrectionFeaturesTest(unittest.TestCase):
    def test_rational_elimination_sanity(self):
        self.assertEqual(rational_rank([[Q(0), Q(0)], [Q(0), Q(0)]]), 0)
        self.assertEqual(
            independent_row_indices(
                [
                    [Q(1, 2), Q(1, 3), Q(0)],
                    [Q(1), Q(2, 3), Q(0)],
                    [Q(0), Q(1), Q(1, 5)],
                    [Q(1, 2), Q(4, 3), Q(1, 5)],
                ]
            ),
            [0, 2],
        )

    def test_exact_scores_and_feature_ranks(self):
        cases = 0
        total_words = 0
        for n in range(2, 9):
            num_words = 1 << n
            for d in range(1, n):
                cases += 1
                total_words += num_words
                r = n - d + 1
                self.assertEqual((d - 1) + r, n)

                direct, correction, scores = build_feature_tables(n, d)

                # Explicit d-dimensional factorization of the direct scores.
                u = [
                    [Q(1 if c == i else 0) for c in range(d)]
                    if i < d - 1
                    else [Q(0)] * (d - 1) + [Q(1)]
                    for i in range(n)
                ]

                for word in range(num_words):
                    v_word = [
                        Q(1) if ((word >> c) & 1) else Q(-1) for c in range(d - 1)
                    ] + [Q(1)]
                    for i in range(n):
                        yes = bool((word >> i) & 1)
                        target = Q(1) if yes else Q(-1)
                        self.assertEqual(dot(u[i], v_word), direct[i][word])
                        self.assertGreaterEqual(correction[i][word], Q(0))
                        # Signed scores exact: direct - correction == +/-1, signed margin == 1.
                        self.assertEqual(scores[i][word], target)
                        self.assertEqual(target * scores[i][word], Q(1))

                # Direct feature rank is d: dedicated rows plus one shared constant row.
                direct_indep = independent_row_indices(direct)
                self.assertEqual(len(direct_indep), d)
                self.assertEqual(direct_indep, list(range(d)))
                for i in range(d, n):
                    self.assertEqual(direct[i], direct[d - 1])

                # Correction feature rank is r = n - d + 1: dedicated rows vanish,
                # remaining r rows are linearly independent.
                for i in range(d - 1):
                    self.assertTrue(all(val == Q(0) for val in correction[i]))
                corr_indep = independent_row_indices(correction)
                self.assertEqual(len(corr_indep), r)
                self.assertEqual(corr_indep, list(range(d - 1, n)))

                # Combined rank is n: all n questions have jointly independent
                # (direct, correction) rows, and net score rows have rank n.
                joint = [d_row + c_row for d_row, c_row in zip(direct, correction)]
                joint_indep = independent_row_indices(joint)
                self.assertEqual(len(joint_indep), n)
                self.assertEqual(joint_indep, list(range(n)))

                score_indep = independent_row_indices(scores)
                self.assertEqual(len(score_indep), n)
                self.assertEqual(score_indep, list(range(n)))

                # Direct and correction row spaces have trivial intersection, so
                # their row-space sum has dimension d + r = n + 1.
                self.assertEqual(d + r, n + 1)
                self.assertEqual(rational_rank(direct + correction), n + 1)

        self.assertEqual(cases, 28)
        self.assertEqual(total_words, 3076)

    def test_explicit_witness_submatrices(self):
        for n in range(2, 9):
            all_yes = (1 << n) - 1
            single_no = [all_yes ^ (1 << i) for i in range(n)]
            for d in range(1, n):
                r = n - d + 1
                direct, correction, scores = build_feature_tables(n, d)

                # d x d direct witness on all-yes and the d-1 dedicated single-no words.
                direct_cols = [all_yes] + single_no[: d - 1]
                direct_sub = [[direct[i][w] for w in direct_cols] for i in range(d)]
                self.assertEqual(rational_rank(direct_sub), d)

                # r x r correction witness on the r shared single-no words is 2 * I_r.
                corr_cols = single_no[d - 1 :]
                corr_sub = [[correction[i][w] for w in corr_cols] for i in range(d - 1, n)]
                for a in range(r):
                    for b in range(r):
                        self.assertEqual(corr_sub[a][b], Q(2) if a == b else Q(0))
                self.assertEqual(rational_rank(corr_sub), r)

                # n x n witness on all-yes and the first n-1 single-no words has rank n
                # for both the score matrix and the joint (direct, correction) rows.
                full_cols = [all_yes] + single_no[: n - 1]
                score_sub = [[scores[i][w] for w in full_cols] for i in range(n)]
                self.assertEqual(rational_rank(score_sub), n)
                joint_sub = [
                    [direct[i][w] for w in full_cols] + [correction[i][w] for w in full_cols]
                    for i in range(n)
                ]
                self.assertEqual(rational_rank(joint_sub), n)


if __name__ == "__main__":
    unittest.main()
