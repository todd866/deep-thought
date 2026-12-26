"""Stationary binary observations can hide an arrow at arbitrary order."""

from fractions import Fraction
import unittest

from atlas.test_two_mark_arrow import (
    iter_movie_weights, mat_mul_int, operator_matrix, positive_chain,
    reverse_bits, scale_matrix,
)


def contrasts(count, offset, n):
    for k in range(1, count):
        yield [0] * offset + [1] * k + [-k] + [0] * (n - offset - k - 1)


def family(r, compact=False):
    """P acts on column functions. The first r states are lit."""
    n = 2 * r + int(not compact)
    p = Fraction(r, n)
    a = [1 - p] * r + [-p] * (n - r)
    b = list(contrasts(r, 0, n))
    x = list(contrasts(n - r, r, n))
    pairs = [[s + t for s, t in zip(bi, xi)] for bi, xi in zip(b, x)]
    edges = [(a, pairs[0])]
    if compact:
        final = [s + t for s, t in zip(a, b[-1])]
    else:
        final = x.pop()
        edges.append((final, a))
    for bi, xi, dest in zip(b, x, pairs[1:] + [final]):
        edges.extend([(bi, dest), (xi, [-v for v in dest])])
    return positive_chain(operator_matrix(n, edges))


class ManyMarkTests(unittest.TestCase):
    def test_all_sparse_samples_through_order_r(self):
        for compact in (False, True):
            for r in range(2, 7):
                with self.subTest(r=r, compact=compact):
                    self.check_order(r, compact)

    def check_order(self, r, compact):
        n = 2 * r + int(not compact)
        p = Fraction(r, n)
        matrix, eps, _ = family(r, compact)
        q, den = scale_matrix(matrix)
        self.assertGreater(min(map(min, q)), 0)
        self.assertEqual([sum(row) for row in q], [den] * n)
        self.assertEqual([sum(col) for col in zip(*q)], [den] * n)
        powers = [q]
        for _ in range(3):
            powers.append(mat_mul_int(powers[-1], q))
        if compact:
            # P^3 - J/n = eps * (P^2 - J/n). The same recurrence
            # continues by multiplication with P.
            for i in range(n):
                for j in range(n):
                    base = Fraction(1, n)
                    self.assertEqual(Fraction(powers[2][i][j], den**3) - base,
                                     eps * (Fraction(powers[1][i][j], den**2) - base))
        else:
            self.assertEqual(powers[3], [[Fraction(den**4, n)] * n] * n)

        def step(row, gap):
            mat = powers[gap - 1]
            return [sum(row[i] * mat[i][j] for i in range(r)) for j in range(r)]

        def check(row, weight, depth):
            self.assertEqual(Fraction(sum(row), weight), p**depth)
            if depth < r:
                for gap in range(1, 5):
                    check(step(row, gap), weight * den**gap, depth + 1)

        check([1] * r, n, 1)

        def moment(gaps):
            row = [1] * r
            for d in gaps:
                row = step(row, d)
            return Fraction(sum(row), n * den**sum(gaps))

        gaps = [2] + [1] * (r - 1)
        self.assertEqual(moment(gaps[::-1]), p**(r+1))
        self.assertEqual(moment(gaps) - moment(gaps[::-1]),
                         p * (1-p) * eps**(r+1))

    def test_shortest_clip(self):
        for r in range(2, 8):
            for compact in (False, True):
                with self.subTest(r=r, compact=compact):
                    self.check_clip(r, compact)

    def check_clip(self, r, compact):
        q, den = scale_matrix(family(r, compact)[0])
        for length, weights, total in iter_movie_weights(q, den, set(range(r)), r + 2):
            self.assertEqual(sum(weights), total)
            symmetric = all(w == weights[reverse_bits(i, length)]
                            for i, w in enumerate(weights))
            self.assertEqual(symmetric, length < r + 2)


if __name__ == "__main__":
    unittest.main()
