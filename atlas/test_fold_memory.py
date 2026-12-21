"""Exhaustive small relabellings and larger one-bit decoder checks."""
from itertools import permutations, product
import unittest


def structure(n):
    xs = range(n)
    k = [(-x) % n for x in xs]
    j = [(1-x) % n for x in xs]
    for f in permutations(xs):
        if all(f[k[x]] == k[f[x]] and f[j[x]] == j[f[x]] for x in xs):
            yield "named", f
        if all(f[k[x]] == j[f[x]] and f[j[x]] == k[f[x]] for x in xs):
            yield "swap", f


class FoldMemory(unittest.TestCase):
    def test_symmetries(self):
        for n in range(2, 9):
            found = set(structure(n))
            expected = {("named", tuple(range(n)))}
            if n % 2:
                b = (n+1)//2
                expected.add(("swap", tuple((b-x) % n for x in range(n))))
            else:
                expected.add(("named", tuple((x+n//2) % n for x in range(n))))
            self.assertEqual(found, expected)

    def test_no_autonomous_colour(self):
        for n in (3, 5, 7):
            flip = next(f for label, f in structure(n) if label == "swap")
            for r in product("ABC", repeat=n):
                if any(r[x] != r[flip[x]] for x in range(n)):
                    continue
                if len(set(zip(r, r[1:]+r[:1]))) == len(set(r)):
                    self.assertEqual(len(set(r)), 1)

    def test_online_decoder(self):
        for n in range(3, 502, 2):
            b = (n+1)//2
            snapshots = [min(x,(b-x) % n) for x in range(n)]
            bits = [(b*x-b*(1+b*b)) % n % 2 for x in range(n)]
            self.assertEqual(len(set(zip(snapshots,bits))), len(set(snapshots)))
            keys = list(zip(bits,snapshots[1:]+snapshots[:1]))
            self.assertEqual(len(set(keys)), n)
            self.assertEqual(len(set(snapshots)), (n+1)//2)
            decoder = dict(zip(keys, snapshots[2:]+snapshots[:2]))
            save = dict(zip(snapshots, bits))
            for t in range(n):
                key = (save[snapshots[t-1]], snapshots[t])
                self.assertEqual(decoder[key], snapshots[(t+1) % n])

    def test_seven(self):
        s = "ABCBADD"
        table = {}
        for t, current in enumerate(s):
            key = (s[t-1] in "CD", current)
            self.assertNotIn(key, table)
            table[key] = s[(t+1) % len(s)]
        self.assertEqual((table[False, "B"], table[True, "B"]), ("C", "A"))
