"""Compute all invariant classes of finite windows using a free incoming column."""
from itertools import permutations, product
from unittest import TestCase


def classes(n, radius, wirings):
    alphabet = range(2**n)
    parent = {w: w for w in product(alphabet, repeat=2*radius+1)}

    def root(w):
        while parent[w] != w:
            parent[w] = parent[parent[w]]
            w = parent[w]
        return w

    for p in wirings:
        permute = [sum(((d >> p[i]) & 1) << i for i in range(n)) for d in alphabet]
        for w in parent:
            d = permute[w[radius] ^ w[radius+1]]
            out = list(w[1:])
            out[radius-1] ^= d
            out[radius] ^= d
            for incoming in alphabet:
                parent[root(w)] = root(tuple(out)+(incoming,))
    return {w: root(w) for w in parent}


class FullMemoryTest(TestCase):
    def test_window_quotient(self):
        for n, radius in [(2, 2), (3, 1)]:
            perms = list(permutations(range(n)))
            for family in [[p] for p in perms] + [perms[1:3], perms]:
                groups = list(range(n))
                for p in family:
                    for i, j in enumerate(p):
                        groups = [groups[i] if a == groups[j] else a for a in groups]
                labels = {}
                for w, component in classes(n, radius, family).items():
                    key = tuple(sum((w[radius] >> i) & 1 for i in range(n)
                                    if groups[i] == g) % 2 for g in set(groups))
                    self.assertEqual(labels.setdefault(key, component), component)
                self.assertEqual(len(set(labels.values())), 2**len(set(groups)))
