"""Finite rational controls for ScatterPairs, ScatterRepeat and ScatterResolution."""
from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from .scatter_check import Line, sq
else:
    from scatter_check import Line, sq


REST = (F(1), F())
HALF_TURN = (F(-1), F())
QUARTER = (F(), F(1))
TILT = (F(3, 5), F(-4, 5))


def rotated(phases):
    """The zero dial has incoming (0, 2^-n). Rotate only the two means."""
    incoming, outgoing = [], []
    for n, (x, y) in enumerate(phases):
        assert x*x + y*y == 1
        mean = F(1, 2**(n+1))
        incoming.append((mean*(x-1), mean*(x+1)))
        outgoing.append((mean*y, mean*y))
    line = Line((F(7), F(-3)), incoming)
    # The next cell taken by undo is on the right of the deque.
    line.outgoing.extend(reversed(outgoing))
    return line


def paired(line):
    # After one step the incoming side is shorter by two cells.
    return tuple(sq(u) + sq(v) for u, v in zip(line.incoming, reversed(line.outgoing)))


def repeat(phases):
    base = rotated([REST]*len(phases))
    other = rotated(phases)
    base.step()
    other.step()
    return tuple(b - a for a, b in zip(paired(base), paired(other), strict=True))


class PairedMeasurementTests(unittest.TestCase):
    def test_same_record_in_both_directions(self):
        phases = (QUARTER, TILT, REST, HALF_TURN)*3
        base, other = rotated([REST]*len(phases)), rotated(phases)
        self.assertNotEqual(base.state(), other.state())
        self.assertEqual(paired(other), tuple(F(1, 4**n) for n in range(len(phases))))
        self.assertEqual(paired(base), paired(other))
        starts = base.state(), other.state()
        energy = base.energy()
        for go, back in ((Line.step, Line.undo), (Line.undo, Line.step)):
            for _ in phases:
                go(base)
                go(other)
                self.assertEqual(base.v, other.v)
                self.assertEqual(other.energy(), energy)
            for _ in phases:
                back(base)
                back(other)
            self.assertEqual((base.state(), other.state()), starts)

    def test_every_repeated_prefix(self):
        for phases in product((REST, TILT, QUARTER), repeat=5):
            loads = tuple(sq(c) for c in reversed(rotated(phases).outgoing))
            delta = repeat(phases)
            self.assertEqual(delta, (-(loads[0]+loads[1]),) +
                             tuple(x-y for x, y in zip(loads, loads[2:])))
            for m in range(1, len(delta)+1):
                self.assertEqual(not any(delta[:m]), not any(loads[:m+1]))

    def test_one_quarter_turn_at_the_junction(self):
        self.assertEqual(repeat([QUARTER] + [REST]*4), (F(-1, 2), F(1, 2), 0, 0))

    def test_distant_turns_survive_a_second_scan(self):
        for tolerance in (F(1, 10), F(1, 10**6), F(1, 10**50)):
            n = 2
            while F(1, 4**n) > tolerance:
                n += 1
            delta = repeat([REST]*n + [QUARTER, TILT, HALF_TURN, REST])
            self.assertGreater(max(map(abs, delta)), 0)
            self.assertLessEqual(max(map(abs, delta)), tolerance)


if __name__ == "__main__":
    unittest.main()
