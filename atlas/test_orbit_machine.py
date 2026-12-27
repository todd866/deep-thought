import unittest
from itertools import permutations

from atlas.orbit_machine import Controller, counts, cycle, period, restrict


class OrbitMachineTests(unittest.TestCase):
    def test_pointed_cycles_and_canonical_replay(self):
        for k in range(2, 8):
            seen = set()
            for p in permutations(range(k)):
                for x in range(k):
                    q = restrict(p, x)
                    self.assertEqual(cycle(p, x), cycle(q, x))
                    self.assertEqual(restrict(p, p[x]), q)
                    seen.add((q, x))
            self.assertEqual(len(seen), counts(k, 1)[0])

    def test_joint_states_and_reverse(self):
        ctl = Controller(4)
        for passive, expected in zip((True, False), counts(4, ctl.length)):
            reached = set()
            for p in ctl.table:
                for j in range(4):
                    s = ctl.load(p, j, passive)
                    for _ in range(ctl.length):
                        reached.add(s)
                        t = ctl.tick(s)
                        self.assertEqual(ctl.back(t), s)
                        s = t
                    self.assertEqual(s, ctl.load(p, p[j], passive))
            self.assertEqual(len(reached), expected)

    def test_one_control_exposes_an_unvisited_cycle(self):
        ctl = Controller(4)
        a, b = (0, 1, 2, 3), (0, 2, 1, 3)
        self.assertEqual(ctl.load(a, 0, True), ctl.load(b, 0, True))
        x, y = ctl.load(a, 0), ctl.load(b, 0)
        for _ in range(3):
            x, left = ctl.lap(x)
            y, right = ctl.lap(y)
            self.assertEqual(left, right)
            self.assertEqual(x[-1], y[-1])
        x, left = ctl.lap(ctl.dial(x))
        y, right = ctl.lap(ctl.dial(y))
        self.assertEqual(left, right)
        self.assertEqual((x[-1][-1], y[-1][-1]), (1, 2))
        with self.assertRaises(ValueError):
            ctl.dial(ctl.tick(x))

    def test_dial_and_measured_lamp_for_every_four_value_input(self):
        ctl = Controller(4)
        ref = "1001111110000111"*ctl.frames+"11"
        for p in ctl.table:
            for x in range(4):
                s, _ = ctl.lap(ctl.load(p, x))
                for j in range(4):
                    t, bits = ctl.lap(s)
                    self.assertEqual(t, ctl.load(p, p[(p[x]+j) % 4]))
                    self.assertEqual(bits, ref)
                    s = ctl.dial(s)

    def test_marker_changes_primitive_period(self):
        for k in (3, 4, 5, 8):
            for marker in (False, True):
                ctl = Controller(k, marker)
                p = tuple(reversed(range(k)))
                state, bits = ctl.lap(ctl.load(p, 1))
                self.assertEqual(state, ctl.load(p, p[1]))
                self.assertEqual(period(bits), ctl.length if marker else 16)
                self.assertEqual((bits+bits[:9]).count("0000111111"), int(marker))
        self.assertEqual(ctl.length, 562)
        self.assertEqual(counts(8, ctl.length), (61595200, 181278720))
