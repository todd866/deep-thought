"""Construct sharp stable-source devices and check the restricted packing."""
from collections import Counter
from itertools import permutations, product
from math import log2
import unittest


def device(m, length, blind):
    idle = 1 if blind else length
    width = idle + (m-1)*length
    states = list(product(range(m), range(m), range(width)))
    step = {x: x for x in states}
    starts = {}
    for r in range(m):
        for j in range(idle):
            starts[r, r, j] = 1
        for rank, c in enumerate(i for i in range(m) if i != r):
            first = (r, c, 0)
            starts[first] = idle
            path = [first] + [(r, r, idle + rank*length+j) for j in range(length)]
            step.update(zip(path, path[1:] + [first]))
    return step, starts


class TestBlank(unittest.TestCase):
    def test_optima(self):
        for m, length, blind in product((2, 3, 5), (1, 2, 7, 32, 1024), (False, True)):
            f, starts = device(m, length, blind)
            self.assertEqual(set(f), set(f.values()))
            self.assertTrue(all(x[0] == y[0] for x, y in f.items()))
            count = Counter()
            total = sum(starts.values())
            cost = 0.
            for x, weight in starts.items():
                r, c, j = x
                if blind:
                    self.assertEqual(j, 0)
                count[r, c] += weight
                p = weight/total
                cost += p*log2(p*len(f))
                if r == c:
                    self.assertEqual(f[x], x)
                else:
                    y = x
                    for _ in range(length):
                        y = f[y]
                        self.assertEqual(y[1], r)
                    self.assertEqual(f[y], x)
            self.assertEqual(len(count), m*m)
            self.assertEqual(set(count.values()), {total//(m*m)})
            self.assertEqual(m*sum(r == c for r, c, _ in starts) == len(starts),
                             blind or length == 1)
            optimum = (log2(1+(m-1)*length) if blind else
                       log2(m)+(1-1/m)*log2(length))
            self.assertAlmostEqual(cost, optimum)

    def test_all_four_state_reserves(self):
        bits = list(product(range(2), repeat=4))
        for f, r in product(permutations(range(4)), bits):
            if any(r[i] != r[f[i]] for i in range(4)):
                continue
            for c in bits:
                matches = {i for i in range(4) if c[i] == r[i]}
                valid = set(range(4))
                for length in range(1, 6):
                    valid = {i for i in range(4) if f[i] in matches & valid}
                    self.assertLessEqual(len(valid & matches) + length*len(valid - matches),
                                         len(matches))
