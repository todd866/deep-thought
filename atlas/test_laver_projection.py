"""Finite Laver checks. Zero represents the last label in each table."""
import unittest


def table(size):
    rows = [[0] * size for _ in range(size)]
    rows[0] = list(range(size))
    for i in range(size - 1, 0, -1):
        first = (i + 1) % size
        x = first
        for j in range(1, size + 1):
            rows[i][j % size] = x
            x = rows[x][first]
    return rows


class LaverProjection(unittest.TestCase):
    def test_periods_and_projection(self):
        previous = None
        for level, expected in enumerate((1, 2, 4, 4, 8, 8, 8, 8, 16), 1):
            n = 2 ** level
            rows = table(n)
            self.assertTrue(all(rows[i][1] == (i + 1) % n for i in range(n)))
            period = next(p for p in range(1, n + 1)
                          if all(rows[1][j] == rows[1][(j+p) % n] for j in range(n)))
            self.assertEqual(period, expected)
            if previous:
                m = n // 2
                self.assertTrue(all(rows[i][j] % m == previous[i % m][j % m]
                                    for i in range(n) for j in range(n)))
            previous = rows

    def test_left_distributivity(self):
        for n in (2, 4, 8, 16, 32, 64):
            rows = table(n)
            for row in rows:
                for j in range(n):
                    self.assertEqual([row[x] for x in rows[j]], [rows[row[j]][x] for x in row])
