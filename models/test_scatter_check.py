"""Exact controls for mean preservation, reversibility and sign consensus."""
from fractions import Fraction as F
import unittest

if __package__:
    from .scatter_check import INITIAL, ZERO, Line, compare, mix, sq
else:
    from scatter_check import INITIAL, ZERO, Line, compare, mix, sq


class ScatterTests(unittest.TestCase):
    def test_gate(self):
        self.assertEqual(mix(INITIAL, ZERO),
                         ((F(11, 15), F(11, 15), F(-7, 15)),
                          (F(8, 15), F(8, 15), F(-16, 15))))
        u = (F(-5, 4), F(7), F(3, 2))
        v, w = mix(INITIAL, u)
        self.assertEqual((sum(v), sum(w)), (sum(INITIAL), sum(u)))
        self.assertEqual(sq(v) + sq(w), sq(INITIAL) + sq(u))
        self.assertEqual(mix(v, w), (INITIAL, u))

    def test_first_return(self):
        for length in (3, 4, 10, 100, 1000):
            with self.subTest(length=length):
                r = compare(length)
                self.assertEqual(r.first_positive, 3)
                self.assertEqual(r.first_difference, length + 1)
                self.assertEqual(r.first_loss, length + 1)
                factor = F(3, 5) ** (length + 1)
                expected = tuple(F(1, 3) + factor * (x - F(1, 3)) for x in INITIAL)
                self.assertEqual(r.open_v, expected)
                self.assertGreater(min(r.open_v), 0)
                self.assertLess(min(r.loop_v), 0)
                # The first outgoing cell re-enters, contributing (4/5)^2 times
                # the original deviations, independently of the queue length.
                self.assertEqual(tuple(a - b for a, b in zip(r.loop_v, r.open_v)),
                                 (F(32, 75), F(32, 75), F(-64, 75)))

    def test_short_loops(self):
        with self.assertRaises(ValueError):
            compare(0)
        for length in (1, 2):
            r = compare(length)
            self.assertEqual(r.first_difference, length + 1)
            self.assertIsNone(r.first_positive)
            self.assertIsNone(r.first_loss)

    def test_fresh_pulse(self):
        # After three zero inputs, a single finite-energy cell perturbs the
        # first unanimous state. Exactly at the threshold the last sign ties.
        for d, sign in ((F(1, 5), 1), (F(301, 1500), 0), (F(1, 4), -1)):
            pulse = (d/2, d/2, -d)
            line = Line(INITIAL, [ZERO] * 3 + [pulse, ZERO])
            initial = line.state()
            energy = F(3) + 3*d*d/2
            for _ in range(3):
                line.step()
                self.assertEqual(line.energy(), energy)
            self.assertEqual(min(line.v), F(17, 375))
            line.step()
            low = min(line.v)
            self.assertEqual(low, F(301, 1875) - F(4, 5)*d)
            self.assertEqual((low > 0) - (low < 0), sign)
            self.assertEqual(line.energy(), energy)
            line.step()
            self.assertGreater(min(line.v), 0)
            for _ in range(5):
                self.assertEqual(line.energy(), energy)
                line.undo()
            self.assertEqual(line.state(), initial)

    def test_repeated_feedback(self):
        cells = [ZERO, (F(-1), F(1), F(2)), (F(3, 7), F(0), F(-1, 7))]
        loop = Line(INITIAL, cells, feedback=True)
        initial, energy = loop.state(), loop.energy()
        for _ in range(20):
            loop.step()
            self.assertEqual(sum(loop.v), 1)
            self.assertEqual(loop.energy(), energy)
        for _ in range(20):
            loop.undo()
            self.assertEqual(loop.energy(), energy)
        self.assertEqual(loop.state(), initial)


if __name__ == "__main__":
    unittest.main()
