"""Check fixed tallies by enumerating each ordering directly."""
from itertools import combinations
import unittest


def direct(i, j):
    a, b = (1, 2, 0, 3, 4), (1, 2, 3, 4, 0)
    outputs = set()
    for slots in combinations(range(i + j), i):
        q = tuple(range(5))
        for k in range(i + j):
            op = a if k in slots else b
            q = tuple(q[x] for x in op)
        outputs.add(q)
    return outputs


class ShortestTally(unittest.TestCase):
    def test_first_full_tally(self):
        smaller = [len(direct(i, n - i)) for n in range(13) for i in range(n + 1)]
        self.assertEqual(max(smaller), 59)
        self.assertEqual([i for i in range(14) if len(direct(i, 13 - i)) == 60], [6, 7])
        self.assertEqual(direct(6, 7), direct(7, 6))


class Prefixes(unittest.TestCase):
    def test_online_private_register(self):
        # Compose by lookup from the left. Compare every prefix cell.
        a, b = (1, 2, 0, 3, 4), (1, 2, 3, 4, 0)
        unit = tuple(range(5))

        def mul(p, q):
            return tuple(p[k] for k in q)

        def inv(p):
            return tuple(p.index(k) for k in unit)

        ref, offsets = {(0, 0): unit}, {(0, 0): {unit}}
        for n in range(1, 14):
            for i in range(n+1):
                j = n-i
                key = i, j
                ref[key] = mul(a, ref[i-1, j]) if i else mul(b, ref[0, j-1])
                seen = set()
                for old, op in [((i-1, j), a), ((i, j-1), b)]:
                    if old not in offsets:
                        continue
                    delta = mul(mul(ref[old], op), inv(ref[key]))
                    moved = {mul(h, delta) for h in offsets[old]}
                    self.assertEqual(len(moved), len(offsets[old]))
                    seen.update(moved)
                self.assertEqual({mul(h, ref[key]) for h in seen}, direct(i, j))
                offsets[key] = seen


if __name__ == "__main__":
    unittest.main()
