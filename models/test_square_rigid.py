"""Verify the spin-parity cancellation without a floating-point solver."""
from itertools import product
import unittest


def pauli(x, z):
    # Matrix units indexed by bit strings. The omitted global phase cancels.
    return {(i ^ x, i): (-1)**((z & i).bit_count()) for i in range(16)}


def replace_twice(matrix, bit):
    out = {}
    for (i, j), c in matrix.items():
        if (i ^ j) & bit:
            continue
        for key in [(i, j), (i ^ bit, j ^ bit)]:
            out[key] = out.get(key, 0) + c
    return out


class Rigid(unittest.TestCase):
    def test_operator_basis(self):
        survivors = []
        for x, z in product(range(16), repeat=2):
            word = pauli(x, z)
            mask = x | z
            # Real Pauli representatives use XZ rather than Y, so the
            # spin sign below includes conjugation of the omitted phase.
            sign = (-1)**((x & z).bit_count())
            flipped = {(15 ^ i, 15 ^ j): c*sign*(-1)**((i ^ j).bit_count())
                       for (i, j), c in word.items()}
            self.assertEqual(flipped, {k: (-1)**mask.bit_count()*c for k, c in word.items()})
            terms = [replace_twice(word, i) for i in (2, 4, 8)]
            keys = set(word).union(*terms)
            result = {k: sum(t.get(k, 0) for t in terms)-2*word.get(k, 0) for k in keys}
            multiplier = 2*(2-(mask & 14).bit_count())
            self.assertTrue(all(c == multiplier*word.get(k, 0) for k, c in result.items()))
            r_zero = mask.bit_count() == 1 or mask == 14
            y_zero = mask & 1 and mask.bit_count() % 2 == 0
            if any(result.values()) and not r_zero and not y_zero:
                survivors.append((x, z, multiplier))
        self.assertEqual(survivors, [(0, 0, 4)])
