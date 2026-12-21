"""Exhaust all binary two-state readers, then test the sharp buffer."""
from itertools import permutations, product
import unittest


def shift_front(cmd, mem):
    return (mem[-1] ^ cmd,) + mem[:-1]


def transition_errors(bits, mem, step, guess):
    errors = []
    for a, b in zip(bits, bits[1:]):
        mem = step(a, mem)
        errors.append(guess(mem, b) ^ a ^ b)
    return tuple(errors), mem


class TransitionErrors(unittest.TestCase):
    def test_all_tables(self):
        inputs = tuple(product(range(2), repeat=4))
        pairs = product(permutations(range(2)), repeat=2)
        for maps, table, last in product(pairs, inputs, range(2)):
            def step(a, m):
                return maps[a][m]

            def guess(m, b):
                return table[2*m+b]

            outputs = {transition_errors(x + (last,), m, step, guess)
                       for x, m in product(inputs, range(2))}
            self.assertEqual(outputs, set(product(inputs, range(2))))

    def test_shift_register_capacity(self):
        def guess(m, b):
            return m[0] ^ b

        for n in range(1, 6):
            for bits in product(range(2), repeat=n+2):
                errors, _ = transition_errors(bits, (0,)*n, shift_front, guess)
                self.assertEqual(errors, (0,)*n + (bits[0],))
