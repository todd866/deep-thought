"""Weighted graph dephasing: gap on nonconstant d versus minimum nontrivial cut."""
from itertools import product
import unittest


def dephase_rate(edges, weights, d):
    return sum(weights[k] * abs(d[i] - d[j]) for k, (i, j) in enumerate(edges))


def rate_words(n, edges, weights, x, y):
    d = [((x >> i) & 1) - ((y >> i) & 1) for i in range(n)]
    return dephase_rate(edges, weights, d)


def min_gap_nonconstant_d(n, edges, weights):
    best = None
    for dt in product((-1, 0, 1), repeat=n):
        if len(set(dt)) == 1:
            continue
        rate = dephase_rate(edges, weights, list(dt))
        best = rate if best is None else min(best, rate)
    return best


def min_nontrivial_cut_weight(n, edges, weights):
    best = None
    for mask in range(1, (1 << n) - 1):
        w = sum(
            weights[k]
            for k, (i, j) in enumerate(edges)
            if ((mask >> i) & 1) != ((mask >> j) & 1)
        )
        best = w if best is None else min(best, w)
    return best


def is_connected(n, edges):
    if n == 0:
        return True
    adj = [[] for _ in range(n)]
    for i, j in edges:
        adj[i].append(j)
        adj[j].append(i)
    seen = {0}
    stack = [0]
    while stack:
        v = stack.pop()
        for u in adj[v]:
            if u not in seen:
                seen.add(u)
                stack.append(u)
    return len(seen) == n


def zero_rate_word_pairs(n, edges, weights):
    return [
        (x, y)
        for x in range(1 << n)
        for y in range(x + 1, 1 << n)
        if rate_words(n, edges, weights, x, y) == 0
    ]


def path_edges(n):
    return tuple((i, i + 1) for i in range(n - 1))


def ring_edges(n):
    return tuple((i, (i + 1) % n) for i in range(n))


def two_clique_edges(n):
    m = n // 2
    es = [
        (i, j)
        for block in (range(m), range(m, n))
        for i in block
        for j in block
        if i < j
    ]
    return tuple(es)


def det_weights(m, seed=271828):
    x = seed
    weights = []
    for _ in range(m):
        x = (1103515245 * x + 12345) & 0x7FFFFFFF
        weights.append(1 + (x % 11))
    return weights


def small_graphs(n):
    graphs = []
    if n >= 2:
        graphs.append(("path", path_edges(n)))
    if n >= 3:
        graphs.append(("ring", ring_edges(n)))
    if n >= 2 and n % 2 == 0:
        graphs.append(("two_clique", two_clique_edges(n)))
    if n == 2:
        graphs.append(("isolates", ()))
    elif n == 3:
        graphs.append(("edge_plus_isolate", ((0, 1),)))
    return graphs


class GraphDephase(unittest.TestCase):
    def test_gap_equals_min_nontrivial_cut(self):
        for n in range(2, 7):
            for name, edges in small_graphs(n):
                for label, weights in (
                    ("unit", [1] * len(edges)),
                    ("det", det_weights(len(edges), seed=n * 17 + len(edges))),
                ):
                    with self.subTest(n=n, graph=name, weights=label):
                        gap = min_gap_nonconstant_d(n, edges, weights)
                        cut = min_nontrivial_cut_weight(n, edges, weights)
                        self.assertIsNotNone(gap)
                        self.assertEqual(gap, cut)

            path = path_edges(n)
            w = det_weights(len(path), seed=31415 + n)
            with self.subTest(n=n, graph="weighted_path", weights="det"):
                self.assertEqual(
                    min_gap_nonconstant_d(n, path, w),
                    min_nontrivial_cut_weight(n, path, w),
                )

    def test_connected_only_zero_word_pair_is_empty_and_all_ones(self):
        for n in range(2, 7):
            all_ones = (1 << n) - 1
            for name, edges in small_graphs(n):
                if not edges or not is_connected(n, edges):
                    continue
                weights = [1] * len(edges)
                with self.subTest(n=n, graph=name):
                    pairs = zero_rate_word_pairs(n, edges, weights)
                    self.assertEqual(pairs, [(0, all_ones)])

    def test_disconnected_has_other_zero_rate_survivors(self):
        cases = [
            (2, "isolates", ()),
            (3, "edge_plus_isolate", ((0, 1),)),
            (4, "two_clique", two_clique_edges(4)),
            (6, "two_clique", two_clique_edges(6)),
        ]
        for n, name, edges in cases:
            weights = [1] * len(edges)
            with self.subTest(n=n, graph=name):
                pairs = zero_rate_word_pairs(n, edges, weights)
                self.assertGreater(len(pairs), 1)
                self.assertIn((0, (1 << n) - 1), pairs)
                self.assertTrue(any(p != (0, (1 << n) - 1) for p in pairs))


    def test_parity_rate(self):
        for n in range(2,7):
            for name, edges in small_graphs(n):
                w = det_weights(len(edges))
                full = (1 << n)-1
                rates = [rate_words(n,edges,w,x,full^x) for x in range(1,full)]
                self.assertEqual(min(rates), 2*min_nontrivial_cut_weight(n,edges,w))

    def test_two_step_echo(self):
        from math import cos, exp, pi
        for d in (-2,-1,0,1,2):
            # Compound Poisson characteristic function, via its jump-count series.
            t = 0.75
            term = exp(-t)
            series = term
            for k in range(1,40):
                term *= t*cos(d*pi/2)/k
                series += term
            self.assertAlmostEqual(series, exp(-abs(d)*t))
            self.assertAlmostEqual(series*series, exp(-abs(d)*(t+t)))
            if d:
                self.assertLess(series*series, exp(-abs(d)*abs(t-t)))
