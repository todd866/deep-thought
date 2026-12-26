"""Exact positive-chain examples for the sharp two-mark observation window."""

from fractions import Fraction
import math
import unittest


LIGHT_MARK = frozenset({0, 1})
ONE_MARK = frozenset({0})


def build_basis(n: int) -> tuple[list[int], list[int], list[list[int]]]:
    if n < 4:
        raise ValueError("n must be at least 4")
    a = [n - 2, n - 2] + [-2] * (n - 2)
    b = [1, -1] + [0] * (n - 2)
    cs: list[list[int]] = []
    for k in range(1, n - 2):
        vec = [0] * n
        for idx in range(2, 2 + k):
            vec[idx] = 1
        vec[2 + k] = -k
        cs.append(vec)
    return a, b, cs


def build_edges(
    a: list[int], b: list[int], cs: list[list[int]]
) -> list[tuple[list[int], list[int]]]:
    m = len(cs)
    if m == 1:
        return [(a, cs[0]), (cs[0], b), (b, a)]
    edges: list[tuple[list[int], list[int]]] = [(a, cs[0]), (b, cs[1])]
    edges.extend((cs[i], cs[i + 1]) for i in range(m - 1))
    edges.extend([(cs[-1], a), (cs[-1], b)])
    return edges


def build_generator_n(n: int) -> list[list[Fraction]]:
    a, b, cs = build_basis(n)
    return operator_matrix(n, build_edges(a, b, cs))


def operator_matrix(n, edges):
    """In an orthogonal basis, each directed edge adds y*x^T/(x^T*x)."""
    mat = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for x, y in edges:
        norm_sq = sum(v * v for v in x)
        for i, yi in enumerate(y):
            if yi:
                row = mat[i]
                for j, xj in enumerate(x):
                    if xj:
                        row[j] += Fraction(yi * xj) / norm_sq
    return mat


def choose_epsilon(n: int, mat_n: list[list[Fraction]]) -> Fraction:
    lcm_den = 1
    for row in mat_n:
        for val in row:
            lcm_den = math.lcm(lcm_den, val.denominator)
    min_scaled = min(
        val.numerator * (lcm_den // val.denominator)
        for row in mat_n
        for val in row
    )
    if min_scaled >= 0:
        raise ValueError("Expected at least one negative entry in N")
    # P = J/n + eps*N has entries (c + scaled_N[i][j]) / (n * c) >= 1 / (n * c) > 0.
    c = 1 - min_scaled
    return Fraction(lcm_den, n * c)


def build_markov_matrix(
    n: int,
) -> tuple[list[list[Fraction]], Fraction, list[list[Fraction]]]:
    return positive_chain(build_generator_n(n))


def positive_chain(mat_n):
    n = len(mat_n)
    eps = choose_epsilon(n, mat_n)
    base = Fraction(1, n)
    mat_p = [[base + eps * mat_n[i][j] for j in range(n)] for i in range(n)]
    return mat_p, eps, mat_n


def scale_matrix(mat_p: list[list[Fraction]]) -> tuple[list[list[int]], int]:
    denom = 1
    for row in mat_p:
        for val in row:
            denom = math.lcm(denom, val.denominator)
    mat_q = [
        [val.numerator * (denom // val.denominator) for val in row]
        for row in mat_p
    ]
    return mat_q, denom


def mat_mul_int(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    n = len(a)
    cols_b = [[b[k][j] for k in range(n)] for j in range(n)]
    return [
        [sum(x * y for x, y in zip(row_a, col_b)) for col_b in cols_b]
        for row_a in a
    ]


def mark_triple_table(
    mat_q: list[list[int]], denom: int, mark: frozenset[int], max_gap: int
) -> dict[tuple[int, int], Fraction]:
    n = len(mat_q)
    powers = [[], mat_q]
    denom_pows = [1, denom]
    for _ in range(2, max_gap + 1):
        powers.append(mat_mul_int(powers[-1], mat_q))
        denom_pows.append(denom_pows[-1] * denom)

    mark_list = sorted(mark)
    in_sums: list[dict[int, int]] = [{}]
    out_sums: list[dict[int, int]] = [{}]
    for k in range(1, max_gap + 1):
        qk = powers[k]
        in_sums.append({j: sum(qk[i][j] for i in mark_list) for j in mark_list})
        out_sums.append({j: sum(qk[j][r] for r in mark_list) for j in mark_list})

    triples: dict[tuple[int, int], Fraction] = {}
    for d in range(1, max_gap + 1):
        for e in range(1, max_gap + 1):
            num = sum(in_sums[d][j] * out_sums[e][j] for j in mark_list)
            triples[(d, e)] = Fraction(num, n * denom_pows[d] * denom_pows[e])
    return triples


def reverse_bits(mask: int, length: int) -> int:
    rev = 0
    for _ in range(length):
        rev = (rev << 1) | (mask & 1)
        mask >>= 1
    return rev


def iter_movie_weights(
    mat_q: list[list[int]], denom: int, mark: frozenset[int], max_len: int
):
    n = len(mat_q)
    mark_idx = tuple(sorted(mark))
    unmark_idx = tuple(j for j in range(n) if j not in mark)
    vecs = [
        [0 if j in mark else 1 for j in range(n)],
        [1 if j in mark else 0 for j in range(n)],
    ]
    common_denom = n
    yield 1, [sum(v) for v in vecs], common_denom

    for length in range(2, max_len + 1):
        next_vecs: list[list[int]] = []
        for mask, vec in enumerate(vecs):
            src = mark_idx if (mask & 1) else unmark_idx
            v0 = [0] * n
            for j in unmark_idx:
                v0[j] = sum(vec[i] * mat_q[i][j] for i in src)
            v1 = [0] * n
            for j in mark_idx:
                v1[j] = sum(vec[i] * mat_q[i][j] for i in src)
            next_vecs.append(v0)
            next_vecs.append(v1)
        vecs = next_vecs
        common_denom *= denom
        yield length, [sum(v) for v in vecs], common_denom


class SharpDirectionDetectionTests(unittest.TestCase):
    def test_basis_and_operator_n4_to_10(self) -> None:
        for n in range(4, 11):
            with self.subTest(n=n):
                a, b, cs = build_basis(n)
                basis = [a, b, *cs]
                self.assertEqual(len(basis), n - 1)
                for i, u in enumerate(basis):
                    self.assertEqual(sum(u), 0)
                    self.assertGreater(sum(v * v for v in u), 0)
                    for j in range(i + 1, len(basis)):
                        self.assertEqual(
                            sum(x * y for x, y in zip(u, basis[j])), 0
                        )

                mat_n = build_generator_n(n)
                for i in range(n):
                    self.assertEqual(sum(mat_n[i]), 0)
                    self.assertEqual(sum(mat_n[r][i] for r in range(n)), 0)

                edges = build_edges(a, b, cs)
                for u in basis:
                    actual = [
                        sum(mat_n[i][j] * u[j] for j in range(n))
                        for i in range(n)
                    ]
                    expected = [Fraction(0)] * n
                    for x, y in edges:
                        if x is u:
                            for i in range(n):
                                expected[i] += y[i]
                    self.assertEqual(actual, expected)

    def test_doubly_stochastic_and_positive_n4_to_10(self) -> None:
        for n in range(4, 11):
            with self.subTest(n=n):
                mat_p, eps, _ = build_markov_matrix(n)
                self.assertGreater(eps, 0)
                for i in range(n):
                    self.assertEqual(sum(mat_p[i]), 1)
                    self.assertEqual(sum(mat_p[r][i] for r in range(n)), 1)
                    for j in range(n):
                        self.assertGreater(mat_p[i][j], 0)
                transpose_p = [[mat_p[j][i] for j in range(n)] for i in range(n)]
                self.assertNotEqual(mat_p, transpose_p)

    def test_mark_triples_sharp_skew_n4_to_10(self) -> None:
        for n in range(4, 11):
            with self.subTest(n=n):
                mat_p, eps, _ = build_markov_matrix(n)
                mat_q, denom = scale_matrix(mat_p)
                triples = mark_triple_table(mat_q, denom, LIGHT_MARK, n - 2)
                for d in range(1, n - 1):
                    for e in range(1, n - 1):
                        if {d, e} == {n - 3, n - 2}:
                            self.assertNotEqual(
                                triples[(d, e)], triples[(e, d)]
                            )
                        else:
                            self.assertEqual(triples[(d, e)], triples[(e, d)])
                expected_skew = Fraction(2 * (n - 2), n * n) * (eps ** (2 * n - 5))
                self.assertEqual(
                    triples[(n - 3, n - 2)] - triples[(n - 2, n - 3)],
                    expected_skew,
                )
                self.assertGreater(expected_skew, 0)

    def test_binary_movies_sharp_length_n4_to_7(self) -> None:
        for n in range(4, 8):
            with self.subTest(n=n):
                mat_p, eps, _ = build_markov_matrix(n)
                mat_q, denom = scale_matrix(mat_p)
                max_len = 2 * n - 4
                for length, weights, common_denom in iter_movie_weights(
                    mat_q, denom, LIGHT_MARK, max_len
                ):
                    self.assertEqual(len(weights), 1 << length)
                    self.assertEqual(sum(weights), common_denom)
                    discrepancies = []
                    for mask in range(1 << length):
                        rev = reverse_bits(mask, length)
                        if rev > mask and weights[mask] != weights[rev]:
                            discrepancies.append((mask, rev))
                    if length < max_len:
                        self.assertEqual(discrepancies, [])
                    else:
                        self.assertGreater(len(discrepancies), 0)
                        witness = (1 << (max_len - 1)) | (1 << (n - 2)) | 1
                        rev_witness = reverse_bits(witness, max_len)
                        expected_skew = Fraction(2 * (n - 2), n * n) * (
                            eps ** (2 * n - 5)
                        )
                        self.assertEqual(
                            Fraction(
                                weights[witness] - weights[rev_witness],
                                common_denom,
                            ),
                            expected_skew,
                        )

    def test_one_mark_negative_control(self) -> None:
        for n in range(4, 11):
            with self.subTest(check="triples", n=n):
                mat_p, _, _ = build_markov_matrix(n)
                mat_q, denom = scale_matrix(mat_p)
                triples = mark_triple_table(mat_q, denom, ONE_MARK, n - 2)
                for d in range(1, n - 1):
                    for e in range(1, n - 1):
                        self.assertEqual(triples[(d, e)], triples[(e, d)])

        for n in range(4, 8):
            with self.subTest(check="movies", n=n):
                mat_p, _, _ = build_markov_matrix(n)
                mat_q, denom = scale_matrix(mat_p)
                max_len = 2 * n - 4
                for length, weights, common_denom in iter_movie_weights(
                    mat_q, denom, ONE_MARK, max_len
                ):
                    self.assertEqual(sum(weights), common_denom)
                    for mask in range(1 << length):
                        rev = reverse_bits(mask, length)
                        if rev > mask:
                            self.assertEqual(weights[mask], weights[rev])


if __name__ == "__main__":
    unittest.main()
