import unittest
from itertools import product

from atlas.area_reset import STEPS, run, shortest, states, step
from atlas.loop_area import geometry, read


class AreaResetTests(unittest.TestCase):
    def test_image_and_repetition(self):
        word = shortest(8)
        self.assertEqual(word, "ENENWSWS")
        self.assertEqual(geometry(word), 2)
        image = {}
        for s in states(False):
            t = run(s, word, False)
            self.assertEqual(s[:2], t[:2])
            self.assertEqual(image.setdefault(s[:2], t), t)
            self.assertEqual(run(t, word, False), t)
        self.assertEqual(len(image), 4)

    def test_exhaust_all_shorter_closed_walks(self):
        # No image pruning here. Shoelace area is independent of the search.
        closed = 0
        for length in (0, 2, 4, 6):
            for xs in product(STEPS, repeat=length):
                w = "".join(xs)
                if w.count("E") != w.count("W") or w.count("N") != w.count("S"):
                    continue
                closed += 1
                if geometry(w) % 2 == 0:
                    self.assertGreater(len({run(s, w, False) for s in states(False)}), 4)
        self.assertEqual(closed, 441)

    def test_reachable_and_projection(self):
        for spare in (False, True):
            reached = {(0, 0, 0)}
            for _ in states(spare):
                reached |= {step(s, c, spare) for s in reached for c in STEPS}
            self.assertEqual(reached, states(spare))
            for s in reached:
                for move in STEPS:
                    self.assertEqual(step(s, move, spare)[:2], read(move, 2, s[:2]))

    def test_extra_state_makes_every_gate_injective(self):
        full = states(True)
        for move in STEPS:
            self.assertEqual({step(s, move, True) for s in full}, full)
        self.assertEqual(run((0, 0, 0), "EW", True), (0, 0, 1))
        self.assertIsNone(shortest(8, spare=True))
        self.assertEqual({run(s, "ENENWSWS", True) for s in full}, full)

    def test_transient_first_move_chooses_origin(self):
        def fork(w):
            return read(w, 2, (int(w[0] in "NS"), 0)) if w else None

        self.assertEqual(fork("EW"), (0, 0))
        self.assertEqual(fork("NS"), (1, 0))
        for n in range(5):
            for letters in product(STEPS, repeat=n):
                suffix = "".join(letters)
                self.assertNotEqual(fork("EW"+suffix), fork("NS"+suffix))
                self.assertEqual(fork("EW"+"EW"+suffix), fork("EW"+"NS"+suffix))
