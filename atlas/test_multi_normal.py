"""Exact Fraction checks for multi-normal curvature peak cost 2(n - d)."""
from fractions import Fraction as Q
from itertools import combinations
import unittest


def dot(a, b):
    return sum((x * y for x, y in zip(a, b)), Q(0))


def solve_cols(cols, rhs):
    d, k = len(rhs), len(cols)
    aug = [[cols[j][r] for j in range(k)] + [rhs[r]] for r in range(d)]
    for c in range(k):
        piv = next((r for r in range(c, d) if aug[r][c]), None)
        if piv is None:
            return None
        aug[c], aug[piv] = aug[piv], aug[c]
        pv = aug[c][c]
        aug[c] = [x / pv for x in aug[c]]
        for r in range(d):
            if r != c and aug[r][c]:
                f = aug[r][c]
                aug[r] = [a - f * b for a, b in zip(aug[r], aug[c])]
    return None if any(aug[r][k] for r in range(k, d)) else [aug[r][k] for r in range(k)]


def sparse_solutions(rows):
    n, d = len(rows), len(rows[0])
    rhs = [sum((u[c] for u in rows), Q(0)) for c in range(d)]
    for k in range(d, 0, -1):
        sols = []
        for idxs in combinations(range(n), k):
            w = solve_cols([rows[i] for i in idxs], rhs)
            if w is not None and all(x >= 0 for x in w) and sum(w, Q(0)) >= n:
                lam = [Q(0)] * n
                for i, x in zip(idxs, w):
                    lam[i] = x
                sols.append((idxs, lam))
        if sols:
            return sols
    return []


def no_cost(rows, yes, v):
    return sum((max(Q(0), 1 + dot(u, v)) for i, u in enumerate(rows) if i not in yes), Q(0))


def lift_context(rows, yes, base, extra=Q(0)):
    shift = max((1 + extra - dot(rows[i], base)) / rows[i][0] for i in yes)
    return [base[0] + shift, *base[1:]]


class MultiNormalTest(unittest.TestCase):
    def test_sparse_weight_lower_bound(self):
        cases = [
            [(Q(1, 2),), (Q(1),), (Q(3, 2),), (Q(5, 2),)],
            [(Q(1), Q(0)), (Q(1), Q(4)), (Q(3), Q(-3))],
            [(Q(1), Q(0)), (Q(2), Q(3)), (Q(3, 2), Q(-2)), (Q(1, 2), Q(1)), (Q(5, 3), Q(-1, 2))],
            [(Q(1), Q(0), Q(0)), (Q(2), Q(1), Q(-1)), (Q(1, 2), Q(-2), Q(3)), (Q(3), Q(2), Q(1)), (Q(3, 2), Q(-1), Q(-2))],
            [(Q(1), Q(0), Q(0))] * 2 + [(Q(1), Q(1), Q(0))] * 2 + [(Q(1), Q(0), Q(1))] * 2,
            [(Q(1), Q(0), Q(0), Q(0)), (Q(2), Q(1), Q(0), Q(-1)), (Q(1, 2), Q(-1), Q(2), Q(1)),
             (Q(3, 2), Q(1), Q(-1), Q(2)), (Q(2, 3), Q(2), Q(1), Q(-2)), (Q(5, 4), Q(-2), Q(-1), Q(1))],
            [(Q(1), Q(1), Q(2)), (Q(2), Q(-1), Q(1)), (Q(3, 2), Q(0), Q(3, 2)), (Q(1, 2), Q(2), Q(5, 2))],
            [(Q(1), Q(2)), (Q(3), Q(-1))],
        ]
        saw_frac = saw_tight = False
        for rows in cases:
            n, d = len(rows), len(rows[0])
            self.assertTrue(all(u[0] > 0 for u in rows))
            rhs = [sum((u[c] for u in rows), Q(0)) for c in range(d)]
            sols = sparse_solutions(rows)
            self.assertTrue(sols)
            for idxs, lam in sols:
                self.assertEqual([sum((lam[i] * rows[i][c] for i in range(n)), Q(0)) for c in range(d)], rhs)
                self.assertGreaterEqual(sum(lam, Q(0)), n)
                self.assertLessEqual(sum(1 for x in lam if x > 0), d)
                saw_frac |= any(0 < x < 1 for x in lam)
                yes = {i for i, x in enumerate(lam) if x >= 1}
                self.assertTrue(yes)
                vs = [lift_context(rows, yes, [Q(0)] * d), lift_context(rows, yes, [Q(0)] * d, Q(1, 2))]
                vs += [lift_context(rows, yes, [s if j == c else Q(0) for j in range(d)])
                       for c in range(1, d) for s in (Q(-2), Q(2))]
                vs.append(lift_context(rows, yes, [-sum((rows[i][c] for i in range(n) if i not in yes), Q(0)) for c in range(d)]))
                if len(idxs) == d:
                    cols_t = list(zip(*(rows[i] for i in idxs)))
                    for y in ([Q(1)] * d, [Q(1) if i in yes else Q(-2) for i in idxs], [Q(3, 2) if j == 0 else Q(1) for j in range(d)]):
                        vs.append(solve_cols(cols_t, y))
                for v in vs:
                    self.assertTrue(all(dot(rows[i], v) >= 1 for i in yes))
                    cost = no_cost(rows, yes, v)
                    self.assertGreaterEqual(cost, 2 * (n - d))
                    saw_tight |= cost == 2 * (n - d)
        self.assertTrue(saw_frac and saw_tight)

    def test_grouped_basis_peak_exact(self):
        for n in range(1, 8):
            for d in range(1, n + 1):
                for groups in ([i % d for i in range(n)], [min(i, d - 1) for i in range(n)]):
                    rows = [tuple(Q(1 if c == g else 0) for c in range(d)) for g in groups]
                    peak = Q(0)
                    for word in range(1 << n):
                        yes = {i for i in range(n) if (word >> i) & 1}
                        v = [Q(1) if any(groups[i] == c for i in yes) else Q(-1) for c in range(d)]
                        for i, u in enumerate(rows):
                            h2 = Q(0) if i in yes else max(Q(0), 1 + dot(u, v))
                            k = dot(u, v) - h2
                            self.assertGreaterEqual(k, 1) if i in yes else self.assertLessEqual(k, -1)
                        cost = no_cost(rows, yes, v)
                        if word in (0, (1 << n) - 1):
                            self.assertEqual(cost, 0)
                        peak = max(peak, cost)
                    self.assertEqual(peak, 2 * (n - d))


if __name__ == "__main__":
    unittest.main()
