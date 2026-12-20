"""Adjacent cyclic products with anchor sign +1."""
from itertools import combinations, product
from unittest import TestCase


def words(n):
    return [(1,) + tuple(1 if b == 0 else -1 for b in w)
            for w in product((0, 1), repeat=n - 1)]


def record(signs):
    n = len(signs)
    return tuple(1 if signs[i] * signs[(i + 1) % n] > 0 else 0 for i in range(n))


def drop(bits, skip):
    return tuple(bits[i] for i in range(len(bits)) if i not in skip)


class RingRecord(TestCase):
    def test_n1_to_8(self):
        for n in range(1, 9):
            size = n + 1
            image = {record(s) for s in words(size)}
            self.assertEqual(image, {r for r in product((0, 1), repeat=size)
                                     if r.count(0) % 2 == 0})
            self.assertEqual(len(image), 2**n)
            self.assertEqual(min(r.count(0) for r in image if 0 in r), 2)
            for i in range(size):
                self.assertEqual(len({drop(r, {i}) for r in image}), 2**n)
            for i, j in combinations(range(size), 2):
                counts = {}
                for r in image:
                    key = drop(r, {i, j})
                    counts[key] = counts.get(key, 0) + 1
                self.assertEqual(set(counts.values()), {2})

    def test_dense_control(self):
        for n in range(2, 9):
            distances = []
            for s in words(n+1)[1:]:
                distances.append(sum(a != b for a, b in combinations(s, 2)))
            self.assertEqual(min(distances), n)
            dense_size = n*(n+1)//2
            self.assertEqual(min(distances)*(n+1), 2*dense_size)
