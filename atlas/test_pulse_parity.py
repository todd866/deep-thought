"""Exhaust every two-state update and readout, including irreversible ones."""
from itertools import product
import unittest


def trace(D, rule, y, length):
    out = []
    for t in range(length):
        key = 2*int((t+1) % D == 0) + y
        out.append(rule[4+key])
        y = rule[key]
    return bytes(out), y


def resolves(row, w):
    double = row+row
    return len({double[i:i+w] for i in range(len(row))}) == len(row)


def deadline(d):
    return d-1 if d >= 5 and d % 2 else d


class PulseParity(unittest.TestCase):
    def test_exhaustive(self):
        for d in range(1, 33):
            w = deadline(d)
            reached = independent = False
            for table in product(range(2), repeat=8):
                for initial in (0, 1):
                    row, state = trace(d, table, initial, 2*d)
                    # A map on two points either swaps them or every orbit
                    # settles to a fixed point in at most one block.
                    if state != initial or row[:d] == row[d:]:
                        continue
                    self.assertFalse(resolves(row, w-1), (d,table,initial))
                    reached |= resolves(row, w)
                    if table[:2] == table[2:4]:
                        independent |= resolves(row, w)
                        if d % 2 == 0:
                            self.assertFalse(resolves(row, 2*d))
            self.assertTrue(reached)
            self.assertEqual(independent, bool(d % 2))

    def test_constructions(self):
        for d in range(1, 101):
            block = (0,1,1,0,0,1,0,1)
            alternating = (1,0,1,0,0,1,1,0)
            row, y = trace(d, block, 0, 2*d)
            self.assertEqual(y, 0)
            self.assertTrue(resolves(row, d))
            row, y = trace(d, alternating, 0, 2*d)
            self.assertEqual(y, 0)
            self.assertEqual(resolves(row,d-1), d >= 5 and d % 2 == 1)
