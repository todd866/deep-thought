"""End-of-cycle classes with all possible unseen incoming columns."""
from itertools import permutations, product
from unittest import TestCase


def count_classes(n, schedule):
    columns = range(2**n)
    windows = list(product(columns, repeat=3))
    parent = {w: w for w in windows}

    def root(w):
        while parent[w] != w:
            parent[w] = parent[parent[w]]
            w = parent[w]
        return w

    for w in windows:
        # Enumerate full input extensions, then observe just the last window.
        for tail in product(columns, repeat=len(schedule)):
            tape = list(w + tail)
            for j, wiring in enumerate(schedule):
                delta = tape[j+1] ^ tape[j+2]
                flip = sum(((delta >> p) & 1) << i for i, p in enumerate(wiring))
                tape[j+1] ^= flip
                tape[j+2] ^= flip
            parent[root(w)] = root(tuple(tape[-3:]))
    return {w: root(w) for w in windows}


class StrobeTest(TestCase):
    def test_cycles(self):
        for n, length in [(2, 3), (3, 2)]:
            for schedule in product(permutations(range(n)), repeat=length):
                labels = list(range(n))
                for p in schedule:
                    for i, j in enumerate(p):
                        labels = [labels[i] if x == labels[j] else x for x in labels]
                classes = count_classes(n, schedule)
                seen = {}
                for (_, a, _), group in classes.items():
                    key = tuple(sum((a >> i) & 1 for i in range(n)
                                    if labels[i] == j) % 2 for j in set(labels))
                    self.assertEqual(seen.setdefault(key, group), group)
                self.assertEqual(len(set(seen.values())), 2**len(set(labels)))
