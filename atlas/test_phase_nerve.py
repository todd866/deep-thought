"""Compare all faces with fully variable groups and the phase record count."""
from collections import Counter
from itertools import combinations, product
from unittest import TestCase

A = (0, 1, 5, 6, 7, 9, 12)
B = (0, 1, 3, 6, 7, 8, 12)


def profiles(y):
    return Counter(b-a for a, b in combinations(y, 2)), Counter(b-a for a, b in zip(y, y[1:]))


def feasible(y, bits):
    # Scale everything by 200. Jitter bound 9, drift bound 60.
    e = max([-60]+[-2*v-9 for v, b in zip(y, bits) if b])
    return e <= 60 and all(2*v+e-9 < 0 for v, b in zip(y, bits) if not b)


class PhaseNerveTest(TestCase):
    def test_identical_distance_histograms(self):
        self.assertEqual(profiles(A), profiles(B))

    def test_all_faces(self):
        for y, expected, bits in ((A, [1, 7, 18, 22, 13, 3, 0, 0], 6),
                                  (B, [1, 7, 18, 23, 16, 6, 1, 0], 7)):
            patterns = [u for u in product((0, 1), repeat=7) if feasible(y, u)]
            counts = []
            for k in range(8):
                total = 0
                for group in combinations(range(7), k):
                    face = not group or y[group[-1]]-y[group[0]] < 9
                    projected = {tuple(u[i] for i in group) for u in patterns}
                    self.assertEqual(face, len(projected) == 2**k)
                    total += face
                counts.append(total)
            self.assertEqual(counts, expected)
            self.assertEqual(sum(counts), len(patterns))
            self.assertEqual((len(patterns)-1).bit_length(), bits)
