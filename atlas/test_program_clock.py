"""Program-clock readout: a single detector at 0 resolves permutations under rotation."""
from itertools import permutations
from math import factorial
import unittest


def hit(sigma, x, t):
    return (sigma[x] + t) % len(sigma) == 0


def full_table(sigma, k):
    n = len(sigma)
    return tuple(tuple(hit(sigma, x, t) for x in range(n)) for t in range(k))


def fixed_trace(sigma, x, k):
    return tuple(hit(sigma, x, t) for t in range(k))


class ProgramClockTest(unittest.TestCase):
    def test_full_table_and_fixed_trace_counts(self):
        for n in range(1, 7):
            perms = list(permutations(range(n)))
            for k in range(n + 1):
                tables = {full_table(sigma, k) for sigma in perms}
                self.assertEqual(len(tables), factorial(n) // factorial(n - k))
                for x in range(n):
                    traces = {fixed_trace(sigma, x, k) for sigma in perms}
                    self.assertEqual(len(traces), min(k + 1, n))

    def test_equal_immediate_tables_distinguished_by_rotation(self):
        a = (0, 1, 2)
        b = (0, 2, 1)
        self.assertEqual(full_table(a, 1), full_table(b, 1))
        self.assertNotEqual(full_table(a, 2), full_table(b, 2))


if __name__ == "__main__":
    unittest.main()
