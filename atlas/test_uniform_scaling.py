"""Exact checks for repeat-and-trim 4x3 Walsh scaling on n = 1..19."""
from fractions import Fraction as Q
import unittest

H4 = [[(-1) ** ((i & j).bit_count()) for j in range(4)] for i in range(4)]
W43 = [[Q(row[j], 2) for j in range(1, 4)] for row in H4]


def dot(a, b):
    return sum((x * y for x, y in zip(a, b)), Q(0))


def repeat_and_trim(n):
    k = (n + 3) // 4
    rows = [
        [Q(0)] * (3 * b) + r + [Q(0)] * (3 * (k - b - 1))
        for b in range(k) for r in W43
    ]
    return k, rows[:n]


def sample_vectors(d):
    return [[Q(int(i == j)) for j in range(d)] for i in range(d)] + [
        [Q(1)] * d,
        [Q((-1) ** j) for j in range(d)],
        [Q(j + 1, 3) for j in range(d)],
        [Q((-1) ** j * (2 * j - 1), j + 2) for j in range(d)],
    ]


class UniformScalingTest(unittest.TestCase):
    def test_walsh_block(self):
        self.assertEqual([row[0] for row in H4], [1, 1, 1, 1])
        self.assertEqual([len(r) for r in W43], [3, 3, 3, 3])
        cols = list(zip(*W43))
        for i in range(3):
            for j in range(3):
                self.assertEqual(dot(cols[i], cols[j]), Q(int(i == j)))

    def test_repeat_and_trim_geometry_and_dim(self):
        for n in range(1, 20):
            k, rows = repeat_and_trim(n)
            self.assertEqual((k, len(rows)), (-(-n // 4), n))
            self.assertLessEqual(Q(k * 3 + 1), Q(3 * n, 4) + 4)
            for i, row in enumerate(rows):
                self.assertEqual(len(row), 3 * k)
                self.assertEqual(dot(row, row), Q(3, 4))
                for j in range(i + 1, n):
                    self.assertLessEqual(abs(dot(row, rows[j])), Q(1, 4))

    def test_contraction_samples(self):
        for n in range(1, 20):
            k, rows = repeat_and_trim(n)
            vecs = sample_vectors(3 * k)
            for v in vecs:
                img_sq = sum((dot(r, v) ** 2 for r in rows), Q(0))
                self.assertLessEqual(img_sq, dot(v, v))
                if n % 4 == 0:
                    self.assertEqual(img_sq, dot(v, v))
            for a, b in zip(vecs[-4:], vecs[-3:] + vecs[-4:-3]):
                lhs = sum(((dot(r, a) - dot(r, b)) ** 2 for r in rows), Q(0))
                rhs = sum(((x - y) ** 2 for x, y in zip(a, b)), Q(0))
                self.assertLessEqual(lhs, rhs)


if __name__ == "__main__":
    unittest.main()
