"""Exact rational checks for the one-normal curvature coupling cost."""
from fractions import Fraction as Q
import unittest


def curvature(u_i, v_w, h2_iw):
    """Sectional curvature K_{i,w} = u_i * v_w - h_{i,w}^2 for one normal."""
    return u_i * v_w - h2_iw


def minimal_v(u, word, gamma):
    """Minimal normal entry v_w achieving margin gamma for all true bits of word."""
    true_u = [u_j for j, u_j in enumerate(u) if (word >> j) & 1]
    if true_u:
        return max(gamma / u_j for u_j in true_u)
    return -max(gamma / u_j for u_j in u)


def minimal_h2_column(u, v_w, word, gamma):
    """Minimal squared couplings h_{i,w}^2 for word given positive u and v_w."""
    return [
        Q(0) if (word >> i) & 1 else max(Q(0), gamma + u_i * v_w)
        for i, u_i in enumerate(u)
    ]


def minimal_table(u, gamma):
    """Return (vs, h2_cols) over all 2^n words w of n bits."""
    u = tuple(Q(x) for x in u)
    gamma = Q(gamma)
    assert u and all(x > 0 for x in u) and gamma > 0
    vs, cols = [], []
    for word in range(1 << len(u)):
        v_w = minimal_v(u, word, gamma)
        vs.append(v_w)
        cols.append(minimal_h2_column(u, v_w, word, gamma))
    return vs, cols


def total_bound(n, gamma):
    return Q(gamma) * n * ((1 << n) - 2)


def peak_bound(n, gamma):
    return 2 * Q(gamma) * (n - 1)


class CurvatureCostTest(unittest.TestCase):
    def assert_valid_table(self, u, gamma, vs, cols):
        n = len(u)
        self.assertEqual(len(vs), 1 << n)
        self.assertEqual(len(cols), 1 << n)
        for word, (v_w, col) in enumerate(zip(vs, cols)):
            self.assertEqual(len(col), n)
            for i, (u_i, h2_iw) in enumerate(zip(u, col)):
                self.assertGreaterEqual(h2_iw, 0)
                k = curvature(u_i, v_w, h2_iw)
                if (word >> i) & 1:
                    self.assertEqual(h2_iw, 0)
                    self.assertGreaterEqual(k, gamma)
                else:
                    self.assertLessEqual(k, -gamma)
        self.assertEqual(cols[0], [Q(0)] * n)
        self.assertEqual(cols[(1 << n) - 1], [Q(0)] * n)

    def test_uniform_equality_n1_to_7(self):
        for n in range(1, 8):
            for gamma in (Q(1), Q(3, 5), Q(7, 4)):
                for c in (Q(1), Q(2, 7), Q(11, 3)):
                    u = [c] * n
                    vs, cols = minimal_table(u, gamma)
                    self.assert_valid_table(u, gamma, vs, cols)

                    col_sums = [sum(col, Q(0)) for col in cols]
                    total = sum(col_sums, Q(0))
                    peak = max(col_sums)

                    self.assertEqual(total, total_bound(n, gamma))
                    self.assertEqual(peak, peak_bound(n, gamma))
                    for word, csum in enumerate(col_sums):
                        wt = word.bit_count()
                        expected = Q(0) if wt in (0, n) else 2 * gamma * (n - wt)
                        self.assertEqual(csum, expected)

    def test_nonuniform_strict_total_and_bounds_n2_to_7(self):
        for n in range(2, 8):
            examples = [
                [Q(1)] * (n - 1) + [Q(101, 100)],
                [Q(99, 100)] + [Q(1)] * (n - 1),
                [Q(i + 1, n + 2) for i in range(n)],
                [Q(3, 2) ** i for i in range(n)],
                [Q(2, 5)] * (n // 2) + [Q(7, 3)] * (n - n // 2),
                [Q((3 * i + 1) % n + 1, (i % 3) + 2) for i in range(n)],
            ]
            for gamma in (Q(1), Q(3, 5), Q(7, 4)):
                for u in examples:
                    self.assertGreater(len(set(u)), 1)
                    vs, cols = minimal_table(u, gamma)
                    self.assert_valid_table(u, gamma, vs, cols)

                    col_sums = [sum(col, Q(0)) for col in cols]
                    total = sum(col_sums, Q(0))
                    peak = max(col_sums)

                    self.assertGreater(total, total_bound(n, gamma))
                    self.assertGreaterEqual(peak, peak_bound(n, gamma))
                    self.assertGreater(peak, peak_bound(n, gamma))

                    # Singleton word for the minimum u_i strictly exceeds 2*gamma*(n-1).
                    min_idx = min(range(n), key=lambda i: u[i])
                    self.assertGreater(col_sums[1 << min_idx], peak_bound(n, gamma))

    def test_minimality_and_invariances(self):
        eps = Q(1, 1000)
        for u in ([Q(1, 2), Q(3, 2)], [Q(2, 3), Q(5, 4), Q(7, 6), Q(11, 5)]):
            n = len(u)
            gamma = Q(3, 5)
            vs, cols = minimal_table(u, gamma)
            self.assert_valid_table(u, gamma, vs, cols)

            # Raising v_0 above -max(gamma/u_j) forces positive h^2 on the min-u coordinate.
            self.assertGreater(
                sum(minimal_h2_column(u, vs[0] + eps, 0, gamma), Q(0)), 0
            )

            for word in range(1, 1 << n):
                v_low = vs[word] - eps
                self.assertTrue(
                    any(
                        curvature(u[j], v_low, Q(0)) < gamma
                        for j in range(n)
                        if (word >> j) & 1
                    )
                )
                # Raising v_w cannot reduce any false entry's minimal h^2.
                v_hi = vs[word] + eps
                hi_col = minimal_h2_column(u, v_hi, word, gamma)
                for i in range(n):
                    self.assertGreaterEqual(hi_col[i], cols[word][i])
                    if not ((word >> i) & 1):
                        self.assertGreater(
                            curvature(u[i], vs[word], cols[word][i] - eps), -gamma
                        )

            # Scaling u preserves h^2; reversing u preserves total and peak.
            _, scaled_cols = minimal_table([Q(5, 3) * x for x in u], gamma)
            self.assertEqual(scaled_cols, cols)
            _, rev_cols = minimal_table(list(reversed(u)), gamma)
            self.assertEqual(
                sum((sum(c, Q(0)) for c in rev_cols), Q(0)),
                sum((sum(c, Q(0)) for c in cols), Q(0)),
            )
            self.assertEqual(
                max(sum(c, Q(0)) for c in rev_cols),
                max(sum(c, Q(0)) for c in cols),
            )

    def test_concrete_n2_values(self):
        u = [Q(1, 2), Q(3, 2)]
        gamma = Q(3, 5)
        vs, cols = minimal_table(u, gamma)
        self.assertEqual(vs, [Q(-6, 5), Q(6, 5), Q(2, 5), Q(6, 5)])
        self.assertEqual(
            cols,
            [[Q(0), Q(0)], [Q(0), Q(12, 5)], [Q(4, 5), Q(0)], [Q(0), Q(0)]],
        )
        self.assertEqual(sum((sum(c, Q(0)) for c in cols), Q(0)), Q(16, 5))
        self.assertEqual(max(sum(c, Q(0)) for c in cols), Q(12, 5))
        self.assertGreater(Q(16, 5), total_bound(2, gamma))
        self.assertGreater(Q(12, 5), peak_bound(2, gamma))


if __name__ == "__main__":
    unittest.main()
