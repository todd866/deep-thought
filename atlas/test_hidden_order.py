import unittest
from collections import defaultdict

A = (1, 2, 0, 3, 4)
B = (1, 2, 3, 4, 0)
ID = (0, 1, 2, 3, 4)


def mul(p, g):
    return (p[g[0]], p[g[1]], p[g[2]], p[g[3]], p[g[4]])


class TestA5PairSignatureSaturation(unittest.TestCase):
    def test_first_saturation_length(self):
        dp = {(0, 0, 0): {ID}}
        prev_max = 1
        sat_len = sat_sig = None
        for length in range(1, 27):
            nxt = defaultdict(set)
            for (a, b, ab), perms in dp.items():
                sa = nxt[(a + 1, b, ab)]
                sb = nxt[(a, b + 1, ab + a)]
                for p in perms:
                    sa.add(mul(p, A))
                    sb.add(mul(p, B))
            dp = nxt
            full = [sig for sig, perms in dp.items() if len(perms) == 60]
            if full:
                sat_len, sat_sig = length, min(full)
                self.assertEqual((sat_len, sat_sig, prev_max), (16, (6, 10, 28), 59))
                break
            prev_max = max(len(perms) for perms in dp.values())
        self.assertIsNotNone(sat_len)
        self.assertEqual(len(dp[sat_sig]), 60)
        self.assertLess(prev_max, 60)


def evaluate(word):
    perm = ID
    for x in word:
        perm = mul(perm, A if x == 'A' else B)
    return perm


def signature(word, depth):
    from itertools import product
    counts = {'': 1}
    patterns = [''.join(p) for k in range(depth, 0, -1)
                for p in product('AB', repeat=k)]
    counts.update(dict.fromkeys(patterns, 0))
    for x in word:
        for p in patterns:
            if p[-1] == x:
                counts[p] += counts[p[:-1]]
    return tuple(counts.values())


class TestSubstitution(unittest.TestCase):
    def test_fixed_pair_by_enumeration(self):
        from itertools import combinations
        results = set()
        for slots in combinations(range(16), 6):
            w = ''.join('A' if i in slots else 'B' for i in range(16))
            if sum(w[i+1:].count('B') for i in slots) == 28:
                results.add(evaluate(w))
        self.assertEqual(len(results), 60)

    def test_three_depths_and_boundaries(self):
        from itertools import combinations
        base = {}
        for slots in combinations(range(13), 6):
            w = ''.join('A' if i in slots else 'B' for i in range(13))
            base[evaluate(w)] = w
        self.assertEqual(len(base), 60)
        code = base
        for depth in range(1, 4):
            self.assertEqual({len(w) for w in code.values()}, {13 ** depth})
            self.assertEqual({evaluate(w) for w in code.values()}, set(base))
            self.assertTrue(all(evaluate(w) == p for p, w in code.items()))
            self.assertEqual(len({signature(w, depth) for w in code.values()}), 1)
            self.assertEqual(signature(code[A] + code[B], depth),
                             signature(code[B] + code[A], depth))
            self.assertNotEqual(evaluate(code[A] + code[B]), evaluate(code[B] + code[A]))
            if depth < 3:
                code = {p: ''.join(code[A if x == 'A' else B] for x in w)
                        for p, w in base.items()}


if __name__ == "__main__":
    unittest.main()
