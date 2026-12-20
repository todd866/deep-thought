"""Exact rational tests for general-n cyclic shared-label slip codes."""
from fractions import Fraction as F
from math import floor
from random import Random
from unittest import TestCase


def params(n):
    M = (1 << (n + 1)) - 1
    return M, (M - 1) // 2


def bin_mod(x, M):
    return floor(M * x / 2) % M


def coord_masks(n):
    M, K = params(n)
    return [
        [sum(1 << k for k in range(M) if (i - (k << j)) % M < K) for i in range(M)]
        for j in range(n)
    ]


def pick_k(indices, n):
    M, K = params(n)
    return next(
        (k for k in range(M) if all((idx - (k << j)) % M < K for j, idx in enumerate(indices))),
        None,
    )


def decode(z, j, k, M):
    return floor(z + F(1, 2 * M) - F(2 * (k << j), M)) % 2


class SlipCyclicTest(TestCase):
    def test_exhaustive_n1_to_4_up_to_cyclic_translation(self):
        for n in range(1, 5):
            M, K = params(n)
            masks, full = coord_masks(n), (1 << M) - 1
            for j, row in enumerate(masks):
                step = 1 << j
                for i, mask in enumerate(row):
                    self.assertEqual(mask.bit_count(), K)
                    rot = ((mask << 1) | (mask >> (M - 1))) & full
                    self.assertEqual(row[(i + step) % M], rot)
            cur = [masks[0][0]]
            for j in range(1, n):
                cur = [m & mj for m in cur for mj in masks[j]]
            self.assertEqual(len(cur), M ** (n - 1))
            self.assertTrue(all(cur), f"uncovered cell for n={n}")

    def test_sampled_n5_to_10(self):
        rng = Random(20261220)
        for n in range(5, 11):
            M, K = params(n)
            cases = [[0] * n, [K - 1] * n, [M - 1] * n, [(j * 3) % M for j in range(n)]]
            cases.extend([rng.randrange(M) for _ in range(n)] for _ in range(250))
            for idxs in cases:
                k = pick_k(idxs, n)
                self.assertIsNotNone(k, f"no label for n={n}, idxs={idxs}")
                self.assertTrue(all((idx - (k << j)) % M < K for j, idx in enumerate(idxs)))

    def test_decode_exact_fractions_and_edges(self):
        rng = Random(20261221)
        for n in range(1, 11):
            M, K = params(n)
            rad, eps = F(1, 2 * M), F(1, 16 * M)
            offs, errs = (F(0), F(1, M), F(2, M) - eps), (-rad, -rad + eps, F(0), rad - eps, rad)
            for m in (-M - 1, -1, 0, 1, M):
                self.assertEqual(floor(M * (F(2 * m, M) - eps) / 2), m - 1)
                self.assertEqual(floor(M * F(2 * m, M) / 2), m)
            for _ in range(25):
                ms = [M * rng.randint(-2, 1) + rng.randrange(M) for _ in range(n)]
                xs = [F(2 * m, M) + rng.choice(offs) for m in ms]
                self.assertEqual([floor(M * x / 2) for x in xs], ms)
                k = pick_k([bin_mod(x, M) for x in xs], n)
                self.assertIsNotNone(k)
                for j, x in enumerate(xs):
                    for b in (0, 1):
                        for e in errs:
                            self.assertEqual(decode(x + b + e, j, k, M), b)
            for q in (-1, 0):
                for k in (0, K):
                    for j in range(n):
                        x0 = F(2 * (M * q + ((k << j) % M)), M)
                        xk = F(2 * (M * q + ((K - 1 + (k << j)) % M)), M) + F(2, M) - eps / 2
                        for b in (0, 1):
                            self.assertEqual(decode(x0 + b - rad, j, k, M), b)
                            self.assertEqual(decode(x0 + b - rad - eps, j, k, M), 1 - b)
                            self.assertEqual(decode(xk + b + rad, j, k, M), b)
                            self.assertEqual(decode(xk + b + rad + eps, j, k, M), 1 - b)

    def test_local_elimination_is_order_independent(self):
        rng = Random(912)
        for n in range(1, 9):
            M, K = params(n)
            for _ in range(10):
                idxs = [rng.randrange(M) for _ in range(n)]
                path = list(range(n)) * 2
                rng.shuffle(path)
                candidates = list(range(M))
                for j in path:
                    candidates = [k for k in candidates if (idxs[j] - (k << j)) % M < K]
                    self.assertTrue(candidates)
                self.assertEqual(min(candidates), pick_k(idxs, n))
