from itertools import product
from math import comb, prod
import unittest

TRIPLES = tuple(product((-1, 1), repeat=3))
CASES = ((1, 2), (1, 4), (1, 8))


def success_exhaustive(n: int, p: int, q: int) -> tuple[int, int]:
    qn = q**n
    num = sum(
        max(prod(q + p * x * y * z for x, y, z in seq), qn)
        for seq in product(TRIPLES, repeat=n)
    )
    return num, 2 * (8 * q) ** n


def success_binomial(n: int, p: int, q: int) -> tuple[int, int]:
    qn = q**n
    a, b = q + p, q - p
    num = sum(
        comb(n, k) * max((a**k) * (b ** (n - k)), qn)
        for k in range(n + 1)
    )
    return num, 2 * (2 * q) ** n


def satisfies_chi2_bound(n: int, p: int, q: int, num: int, den: int) -> bool:
    q2n = q ** (2 * n)
    lhs = (4 * num - 2 * den) ** 2 * q2n
    rhs = (den**2) * ((q * q + p * p) ** n - q2n)
    return lhs <= rhs


def first_n_for_75pct(p: int, q: int) -> int:
    n = 1
    while n <= 256:
        num, den = success_binomial(n, p, q)
        if 4 * num >= 3 * den:
            return n
        n += 1
    raise AssertionError("threshold outside test range")


class TestTripleSignDetection(unittest.TestCase):
    def test_exhaustive_matches_binomial_up_to_n4(self) -> None:
        for p, q in CASES:
            for n in range(5):
                ex_num, ex_den = success_exhaustive(n, p, q)
                bi_num, bi_den = success_binomial(n, p, q)
                self.assertEqual(ex_num * bi_den, bi_num * ex_den)
                self.assertTrue(satisfies_chi2_bound(n, p, q, bi_num, bi_den))
                if n == 1:
                    self.assertEqual(
                        (4 * bi_num - 2 * bi_den) ** 2 * (q * q),
                        (bi_den**2) * (p * p),
                    )

    def test_first_n_for_75pct_and_chi2_bound(self) -> None:
        first_ns = {}
        for p, q in CASES:
            n = first_n_for_75pct(p, q)
            first_ns[(p, q)] = n
            prev_num, prev_den = success_binomial(n - 1, p, q)
            num, den = success_binomial(n, p, q)
            self.assertLess(4 * prev_num, 3 * prev_den)
            self.assertGreaterEqual(4 * num, 3 * den)
            self.assertTrue(satisfies_chi2_bound(n - 1, p, q, prev_num, prev_den))
            self.assertTrue(satisfies_chi2_bound(n, p, q, num, den))
            self.assertGreaterEqual((q * q + p * p) ** n, 2 * (q ** (2 * n)))


if __name__ == "__main__":
    unittest.main()
