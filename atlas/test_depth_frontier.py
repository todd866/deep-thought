"""Exact depth frontier for parent-child swaps on a complete phase tree."""
from fractions import Fraction as Q
from unittest import TestCase

from atlas.test_balanced_torus import encode, squared

ONE = (Q(1), Q(0))
NEG = (Q(-1), Q(0))


def tree_adj(n):
    adj = [[] for _ in range(n)]

    def walk(start, length, parent):
        if not length:
            return
        if parent is not None:
            adj[start].append(parent)
            adj[parent].append(start)
        if length == 1:
            return
        mid = (length - 1) // 2 + 1
        left_len = mid - 1
        right_len = length - mid
        if left_len:
            walk(start + 1, left_len, start)
        if right_len:
            walk(start + mid, right_len, start)

    walk(0, n, None)
    return adj


def reachable(adj, start, swaps):
    seen = {start}
    frontier = {start}
    for _ in range(swaps):
        nxt = set()
        for u in frontier:
            for v in adj[u]:
                nxt.add(v)
        frontier = nxt - seen
        seen |= nxt
    return seen


def encoded_sq_gap(neg_index, k):
    base = [ONE] * k
    alt = list(base)
    alt[neg_index] = NEG
    return squared(encode(base), encode(alt))


def max_sq_gap(b, depth):
    scale = Q(2 ** (b + 1) - 1, 2**depth)
    return Q(4) * scale * scale


def one_shot_accuracy(gap):
    return (Q(1) + gap / 2) / 2


def encoded_gap_at_depth(b, depth):
    return Q(2) * Q(2 ** (b + 1) - 1, 2**depth)


class DepthFrontier(TestCase):
    def test_swap_budgets_through_depth_seven(self):
        for depth in range(1, 8):
            k = 2 ** depth - 1
            adj = tree_adj(k)
            with self.subTest(depth=depth):
                for budget in range(depth):
                    want = max_sq_gap(budget, depth)
                    left = budget
                    self.assertEqual(encoded_sq_gap(left, k), want)
                    reach = reachable(adj, 0, budget)
                    self.assertEqual(len(reach), 2 ** (budget + 1) - 1)
                    for pos in reach:
                        self.assertLessEqual(encoded_sq_gap(pos, k), want)
                    best = max(reach, key=lambda pos: encoded_sq_gap(pos, k))
                    self.assertEqual(best, left)

                first = depth - 1
                for budget in range(depth):
                    gap = encoded_gap_at_depth(budget, depth)
                    self.assertEqual(encoded_sq_gap(budget, k), gap * gap)
                for budget in range(first):
                    self.assertLess(
                        one_shot_accuracy(encoded_gap_at_depth(budget, depth)),
                        Q(3, 4),
                    )
                self.assertGreaterEqual(
                    one_shot_accuracy(encoded_gap_at_depth(first, depth)),
                    Q(3, 4),
                )
