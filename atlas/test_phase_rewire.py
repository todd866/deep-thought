"""Compare every truth table on three bits to the orbit classification."""
from itertools import combinations, permutations, product
from unittest import TestCase


class RewireTest(TestCase):
    def test_every_family(self):
        wirings = list(permutations(range(3)))
        inputs = list(product((0, 1), repeat=3))
        edges = {}
        for p in wirings:
            edges[p] = set()
            for a, b in product(inputs, repeat=2):
                out = tuple(b[i] ^ a[p[i]] ^ b[p[i]] for i in range(3))
                edges[p].add((inputs.index(a), inputs.index(out)))
        for size in range(7):
            for family in combinations(wirings, size):
                group = list(range(3))
                for p in family:
                    for i, j in enumerate(p):
                        group = [group[i] if g == group[j] else g for g in group]
                signatures = [tuple(sum(a[i] for i in range(3) if group[i] == g) % 2
                                    for g in set(group)) for a in inputs]
                moves = set().union(*(edges[p] for p in family))
                for table in product((0, 1), repeat=8):
                    stable = all(table[i] == table[j] for i, j in moves)
                    factors = len(set(zip(signatures, table))) == len(set(signatures))
                    self.assertEqual(stable, factors)
