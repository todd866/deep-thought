"""Propagate all possible counter readings and check feedback marginals."""
import unittest
from collections import Counter
from itertools import product, combinations


def consistent(n, m, edges, sources):
    steps = [(e, 0) for e in edges] + [((i,), 1) for i in sources]
    values = {(0, 0, 0): 0}
    todo = list(values)
    while todo:
        x = todo.pop()
        for support, delta in steps:
            y = tuple((v + (i in support)) % n for i, v in enumerate(x))
            expected = (values[x] + delta) % m
            if y not in values:
                todo.append(y)
                values[y] = expected
            elif values[y] != expected:
                return False
    assert len(values) == n**3
    return True


class RecordEvents(unittest.TestCase):
    def test_all_connected_triples(self):
        vertices = range(3)
        for size in (2, 3):
            for edges in combinations(combinations(vertices, 2), size):
                for flags in product(range(2), repeat=3):
                    sources = [i for i in vertices if flags[i]]
                    if not sources:
                        continue
                    aligned = any(all(c[i] != c[j] for i, j in edges)
                                  and all(c[i] == 0 for i in sources)
                                  for c in product(range(2), repeat=3))
                    for n, m in product(range(2, 6), range(1, 7)):
                        self.assertEqual(consistent(n, m, edges, sources),
                                         n % m == 0 and (2 % m == 0 or aligned))

    def test_exchange(self):
        for n in (2, 3, 8):
            def swap(x, memory):
                value = (x[0] - x[1] + x[2] - x[3]) % n
                return ((x[0] + memory - value) % n,) + x[1:], value
            for target in range(n):
                outputs = []
                for x in product(range(n), repeat=4):
                    y, old = swap(x, target)
                    self.assertEqual(swap(y, old), (x, target))
                    self.assertEqual((y[0] - y[1] + y[2] - y[3]) % n, target)
                    outputs.append(y)
                for i in range(4):
                    counts = Counter(y[:i] + y[i+1:] for y in outputs)
                    self.assertEqual(len(counts), n**3)
                    self.assertEqual(set(counts.values()), {n})
