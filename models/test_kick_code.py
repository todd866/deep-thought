"""Compare layouts on an open line, including an exact shared endpoint."""
import unittest
from itertools import product

if __package__:
    from .kick_code import evolve, rewind, decode, compare
else:
    from kick_code import evolve, rewind, decode, compare


class LineCodeTests(unittest.TestCase):
    def test_open_cone_without_faults(self):
        for bits in product((0, 1), repeat=10):
            cells = list(zip(bits[::2], bits[1::2]))
            end = evolve(cells, 2)
            self.assertEqual(rewind(end, 2), (cells[2][0],))

    def test_same_record_for_different_messages(self):
        # The two runs are quiet beyond the displayed cone. In the
        # second run only, the initial second bit at site one is high.
        sites = range(-3, 15)
        silence = [(0, 0) for _ in sites]
        chord = [(int(0 <= j < 3), int(j == 1)) for j in sites]
        late = evolve(silence, 3, (3, 2))
        early = evolve(chord, 3, (1, 3))
        self.assertEqual(early, late)
        self.assertEqual(late, tuple((0, int(j == 2)) for j in range(15)))
        self.assertEqual(rewind(late, 3)[:3], (1, 1, 0))

    def test_same_budget_different_layout(self):
        self.assertEqual(compare(3), {"ticks": 3, "runs_per_layout": 1072,
                                     "interleaved_failures": 0, "adjacent_failures": 128})
        for delay in range(5):
            trial = compare(delay)
            self.assertEqual(trial["interleaved_failures"], 0)
            self.assertEqual(bool(trial["adjacent_failures"]), delay >= 3)

    def test_reject_incomplete_windows(self):
        for delay in (-1, 0.5, True, 5):
            with self.assertRaises(ValueError):
                evolve([(0, 0)] * 5, delay)
        for fault in ((-1, 0), (4, 0), (2, -2), (0, 12)):
            with self.assertRaises(ValueError):
                evolve([(0, 0)] * 15, 3, fault)
        with self.assertRaises(ValueError):
            decode([(0, 0)] * 14, 3)


if __name__ == "__main__":
    unittest.main()
