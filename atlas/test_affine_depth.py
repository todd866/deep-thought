from collections import defaultdict
from itertools import product
import math, unittest

UNITS = [(n, r) for n in range(2, 19) for r in range(1, n) if math.gcd(r, n) == 1]

def deck(word, d):
    cnt = {"": 1}
    for ch in word:
        for p, c in list(cnt.items()):
            if len(p) < d:
                cnt[p + ch] = cnt.get(p + ch, 0) + c
    return cnt

def step(ch, xs, r, n):
    return tuple((y + 1) % n for y in xs) if ch == "A" else tuple((r * y) % n for y in xs)

def eval_word(word, r, n):
    xs = tuple(range(n))
    for ch in reversed(word):
        xs = step(ch, xs, r, n)
    return xs

class TestAffineDecks(unittest.TestCase):
    def test_word_groups(self):
        words = ["".join(t) for k in range(9) for t in product("AB", repeat=k)]
        groups = {d: defaultdict(list) for d in (1, 2, 3)}
        for w in words:
            cnt = deck(w, 3)
            for d in (1, 2, 3):
                groups[d][frozenset((p, c) for p, c in cnt.items() if len(p) <= d)].append(w)
        for n, r in UNITS:
            maps = {"": tuple(range(n))}
            for w in words[1:]:
                maps[w] = step(w[0], maps[w[1:]], r, n)
            for d in (1, 2, 3):
                bound = n // math.gcd(n, (1 - r) ** d)
                for grp in groups[d].values():
                    self.assertLessEqual(len({maps[w] for w in grp}), bound)

    def test_witness_pairs(self):
        for n, r in UNITS:
            tail = "B" * (next(k for k in range(1, n) if pow(r, k, n) == 1) - 1)
            u, v = "A", ""
            for d in (1, 2, 3):
                u, v = u + "B" + v + tail, v + "B" + u + tail
                self.assertEqual(deck(u, d), deck(v, d))
                fu, fv = eval_word(u, r, n), eval_word(v, r, n)
                for f in (fu, fv):
                    self.assertEqual(f, tuple((x + f[0]) % n for x in range(n)))
                self.assertEqual((fu[0] - fv[0]) % n, ((1 - r) ** d) % n)

class CommonRecord(unittest.TestCase):
    def test_full_residual_set(self):
        from math import gcd
        for n, r in [(15, 4), (15, 11), (15, 14), (9, 4), (8, 3), (7, 2), (6, 1)]:
            order = next(k for k in range(1, n+1) if pow(r, k, n) == 1)
            u, v = 'A', ''
            for d in range(1, 5):
                t = 'B' * (order-1)
                u, v = v+'B'+u+t, u+'B'+v+t
                words = [u*i + v*(n-i) for i in range(n)]
                self.assertEqual(len({frozenset(deck(w, d).items()) for w in words}), 1)
                outputs = {(eval_word(w, r, n)[0]-eval_word(words[0], r, n)[0]) % n for w in words}
                self.assertEqual(outputs, set(range(0, n, gcd(n, (r-1)**d))))


if __name__ == "__main__":
    unittest.main()
