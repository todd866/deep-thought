"""Independent finite checks. Here the newest colour is at the right end."""

from collections import Counter
from fractions import Fraction
from itertools import product
import unittest


def step(word, color):
    return word[:-1] if word and word[-1] == color else word + (color,)


def edge(u, v):
    return v if len(v) > len(u) else u


def radial_alive_dp(q, max_h):
    b = q - 1
    levels = [{1: 1}]
    for _ in range(max_h):
        nxt = Counter()
        for d, count in levels[-1].items():
            if d > 1:
                nxt[d - 1] += count
            nxt[d + 1] += b * count
        levels.append(dict(nxt))
    return levels


def enumerate_one_sided(q, h):
    counts = Counter()
    for moves in product(range(q), repeat=h):
        w = (0,)
        for c in moves:
            w = step(w, c)
            if not w:
                break
        else:
            counts[len(w)] += 1
    return dict(counts)


def run_memory(start, moves, payload, lamps, reg):
    w = start
    spent = []
    for c, x in zip(moves, payload):
        nxt = step(w, c)
        e = edge(w, nxt)
        y = lamps[e]
        lamps[e] = x
        reg ^= x & y
        spent.append(y)
        w = nxt
    return w, reg, tuple(spent)


class TreeWalkAndMemoryTest(unittest.TestCase):
    def test_one_sided_dp_and_harmonic_identity(self):
        for q in (2, 3, 4):
            b = q - 1
            dp = radial_alive_dp(q, 6)
            expected = 1 - Fraction(1, b)
            for h, dp_counts in enumerate(dp):
                counts = enumerate_one_sided(q, h)
                self.assertEqual(counts, dp_counts)
                total = q**h
                escape = sum(
                    (
                        Fraction(count, total) * (1 - Fraction(1, b**d))
                        for d, count in counts.items()
                    ),
                    Fraction(0),
                )
                self.assertEqual(escape, expected)

    def test_two_sided_central_crossing_q3(self):
        q = 3
        dp = radial_alive_dp(q, 4)
        p_one = [Fraction(sum(counts.values()), q**h) for h, counts in enumerate(dp)]
        for h_left in range(5):
            pre_starts = []
            for pre in product(range(q), repeat=h_left):
                w = ()
                for c in reversed(pre):
                    w = step(w, c)
                pre_starts.append((pre, w))
            for h_right in range(5):
                posts = tuple(product(range(q), repeat=h_right))
                once = 0
                for pre, start in pre_starts:
                    for post in posts:
                        w = start
                        crossings = 0
                        for c in (*pre, 0, *post):
                            nxt = step(w, c)
                            if edge(w, nxt) == (0,):
                                crossings += 1
                            w = nxt
                        if crossings == 1:
                            once += 1
                self.assertEqual(
                    Fraction(once, q ** (h_left + h_right)),
                    p_one[h_left] * p_one[h_right],
                )

    def test_local_reversible_memory_with_repeats(self):
        start = ()
        moves = (0, 1, 2, 2, 1, 1, 0)
        w = start
        path_edges = []
        for c in moves:
            nxt = step(w, c)
            path_edges.append(edge(w, nxt))
            w = nxt
        edge_counts = Counter(path_edges)
        edges = tuple(edge_counts)
        one_pass = [(i, e) for i, e in enumerate(path_edges) if edge_counts[e] == 1]
        self.assertEqual([e for _, e in one_pass], [(0,), (0, 1, 0)])
        self.assertEqual(
            {e: k for e, k in edge_counts.items() if k > 1},
            {(0, 1): 3, (0, 1, 2): 2},
        )

        rev_moves = tuple(reversed(moves))
        all_ones_saw_zero_write = False
        all_ones_saw_one_write = False
        saw_reg_flip = False

        for a0 in (0, 1):
            for init_bits in product((0, 1), repeat=len(edges)):
                init_lamps = dict(zip(edges, init_bits))
                all_ones = all(init_bits)
                for payload in product((0, 1), repeat=len(moves)):
                    lamps = dict(init_lamps)
                    end_w, end_a, spent = run_memory(start, moves, payload, lamps, a0)
                    self.assertEqual(
                        end_a, a0 ^ (sum(x & y for x, y in zip(payload, spent)) % 2)
                    )
                    if end_a != a0:
                        saw_reg_flip = True
                    self.assertEqual(
                        [(lamps[e], spent[i]) for i, e in one_pass],
                        [(payload[i], init_lamps[e]) for i, e in one_pass],
                    )
                    if all_ones:
                        written = {lamps[e] for _, e in one_pass}
                        if 0 in written:
                            all_ones_saw_zero_write = True
                        if 1 in written:
                            all_ones_saw_one_write = True

                    back_w, back_a, recovered = run_memory(
                        end_w, rev_moves, tuple(reversed(spent)), lamps, end_a
                    )
                    self.assertEqual(
                        (back_w, back_a, lamps, tuple(reversed(recovered))),
                        (start, a0, init_lamps, payload),
                    )

        self.assertTrue(all_ones_saw_zero_write)
        self.assertTrue(all_ones_saw_one_write)
        self.assertTrue(saw_reg_flip)
