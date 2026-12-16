"""Check the signed cycle prediction against the original row equations."""
from itertools import product
import unittest

if __package__:
    from .cycle_check import block, grid, kernel_size
else:
    from cycle_check import block, grid, kernel_size


PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 61, 127)


class CycleTests(unittest.TestCase):
    def test_all_vectors(self):
        for p, q in ((3, 2), (3, 3), (5, 3), (3, 5)):
            d = 2**q - 1
            for bit in (True, False):
                count = sum(not any(grid(y, bit, d)) for y in product(range(d), repeat=p))
                self.assertEqual(count, kernel_size(p, bit, q), (p, bit, q))

    def test_odd_prime_signature(self):
        for p, q, bit in product(PRIMES, PRIMES, (True, False)):
            expected = 2**q - 1 if bit and p == q else 1
            self.assertEqual(kernel_size(p, bit, q), expected, (p, bit, q))

    def test_controls(self):
        self.assertEqual(kernel_size(9, True, 3), 7)
        for p in PRIMES:
            self.assertEqual(kernel_size(p, False, 2), 3)

    def test_grid_resolution(self):
        for p in (3, 5, 7):
            for y in product(range(2), repeat=p):
                self.assertEqual(grid(y, True, 2), grid(y, False, 2))
            y = (1,) + (0,) * (p - 1)
            self.assertEqual(grid(y, True, 4)[-1], 3)
            self.assertEqual(grid(y, False, 4)[-1], 1)

    def test_drive(self):
        for p, bit in product(PRIMES, (True, False)):
            rates = block((1,) * (p - 1) + (0,), bit)
            self.assertEqual(max(map(abs, rates)), 2)
            self.assertEqual(sum(v * v for v in rates), p + 3)


if __name__ == "__main__":
    unittest.main()
