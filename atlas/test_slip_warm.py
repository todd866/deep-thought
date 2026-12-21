"""Physical end detector at tick zero and after each moving update."""
from itertools import product
import unittest
from atlas.test_slip_duplex import PREP, step, tap


def trace(x, wire, delay, ticks):
    w = list(wire)
    out = [w[0]]
    for t in range(ticks):
        x = step(x, t-delay if t >= delay else t, t >= delay)
        w = w[1:]+w[:1]
        tap(x, w, t, False)
        out.append(w[0])
    return tuple(out)


def depth(n, delay, extra):
    # Comparing a cell on successive circuits removes the initial bit.
    length = 2*n+1
    echoes = []
    for x in product(PREP, repeat=n):
        raw = trace(x, [0]*length, delay, 4*n+extra)
        echoes.append(tuple(a ^ b for a, b in zip(raw, raw[length:])))
    for m in range(2*n, 2*n+extra+1):
        if len({e[:m] for e in echoes}) == 4**n:
            return length+m
    return None


class Warm(unittest.TestCase):
    def test_all_rotors_and_wires(self):
        for n in (1, 2, 3):
            outputs = set()
            for x in product(PREP, repeat=n):
                for wire in product((0, 1), repeat=2*n+1):
                    y = trace(x, wire, 2*n, 4*n)
                    self.assertEqual(y[:2*n+1], wire)
                    outputs.add(y)
            self.assertEqual(len(outputs), 2**(4*n+1))

    def test_first_possible_recovery(self):
        for n, immediate in enumerate((5, 9, 14, 23, 27, 33), 1):
            self.assertEqual(depth(n, 0, 8), immediate)
            self.assertEqual(depth(n, 2*n, 0), 4*n+1)

    def test_immediate_collision(self):
        a = trace((5, 2, 5), (0, 1, 1, 0, 1, 0, 0), 0, 13)
        b = trace((2, 12, 9), (0,)*7, 0, 13)
        self.assertEqual(a[:13], b[:13])
        self.assertNotEqual(a[13], b[13])
