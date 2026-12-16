"""Exact finite windows of ScatterPast, with the omitted tail counted separately."""
from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from .scatter_check import Line, sq
else:
    from scatter_check import Line, sq


ZERO = (F(0), F(0))
TOTAL = F(34, 3)


def tape(bits):
    """Coordinates are ordered False, True as in ScatterPast.tape."""
    previous = F(0)
    for n, bit in enumerate(bits):
        value = F(1 if bit else -1, 2**n)
        yield F(3, 2) * previous, F(5, 2) * value
        previous = value


def tail_energy(n):
    # Cell 0 costs 25/4. From cell 1 the costs are 61/16, 61/64, ...
    return TOTAL if n == 0 else F(61, 3 * 4**n)


def distance_sq(left, right):
    return sum(sq((a-c, b-d)) for (a, b), (c, d) in zip(left, right, strict=True))


class ScatterPastTests(unittest.TestCase):
    def test_all_short_futures(self):
        for n in range(8):
            profile = tuple(F(25, 4) if k == 0 else F(61, 4**(k+1)) for k in range(n))
            for bits in product((False, True), repeat=n):
                line = Line(ZERO, tape(bits))
                start = line.state()
                self.assertEqual(tuple(map(sq, line.incoming)), profile)
                self.assertEqual(line.energy() + tail_energy(n), TOTAL)
                for k, bit in enumerate(bits):
                    line.step()
                    self.assertEqual(sum(line.v), 0)
                    self.assertEqual(abs(line.v[1]), F(1, 2**k))
                    self.assertEqual(line.v[1] > 0, bit)
                    self.assertEqual(line.energy() + tail_energy(n), TOTAL)
                for _ in bits:
                    line.undo()
                self.assertEqual(line.state(), start)

    def test_common_past(self):
        depth = 64
        for bits in ((True,) * 8, (False,) * 8, (True, False) * 4):
            line = Line(ZERO, tape(bits))
            line.outgoing.extend([ZERO] * depth)
            start = line.state()
            for k in range(1, depth + 1):
                line.undo()
                self.assertEqual(line.v, ZERO)
                self.assertEqual(tuple(line.outgoing), (ZERO,) * (depth - k))
                self.assertEqual(tuple(line.incoming), (ZERO,) * k + start[1])
            for _ in range(depth):
                line.step()
                self.assertEqual(line.v, ZERO)
            self.assertEqual(line.state(), start)

    def test_weighted_distance(self):
        # Append the first bit of a common continuation. It exposes the
        # delayed contribution from the last possible mismatch.
        words = list(product((False, True), repeat=4))
        for a, b in product(words, repeat=2):
            expected = sum(F(34, 4**k) for k in range(4) if a[k] != b[k])
            self.assertEqual(distance_sq(tape(a + (False,)), tape(b + (False,))), expected)

    def test_late_flip(self):
        k = 256
        left = Line(ZERO, tape((True,) * (k + 2)))
        right = Line(ZERO, tape((True,) * k + (False, True)))
        delta = distance_sq(left.incoming, right.incoming)
        self.assertEqual(delta, F(34, 4**k))
        self.assertLess(delta, F(1, 10**150))
        self.assertEqual(left.energy(), right.energy())
        for _ in range(k):
            left.step()
            right.step()
            self.assertEqual(left.v, right.v)
        left.step()
        right.step()
        self.assertEqual((left.v[1], right.v[1]), (F(1, 2**k), F(-1, 2**k)))
        left.step()
        right.step()
        self.assertEqual(left.v, right.v)
        self.assertEqual(distance_sq(left.outgoing, right.outgoing), delta)


if __name__ == "__main__":
    unittest.main()
