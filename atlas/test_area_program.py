import unittest
from itertools import product
from math import factorial

from atlas.area_program import moves, programs, replay, step


class AreaProgramTests(unittest.TestCase):
    def test_all_permutations_at_one_public_trace(self):
        # Replay every frame on every register input from the unit moves.
        # Each restores both coordinates and phase, so composing the measured
        # tables gives exact replay without rerunning identical prefixes.
        for k, horizon in enumerate((0, 1, 2, 6, 11, 18, 25, 35), 1):
            found = programs(k)
            self.assertEqual(len(found), factorial(k))
            self.assertEqual(max(map(len, found.values())), horizon)
            m = 3
            reference = replay(moves(".", m), m, k, 0)[1]
            self.assertEqual(len(reference), 16)
            self.assertEqual([n for n, s in enumerate(reference, 1) if s[4]], [8, 16])
            tables = {}
            for op in "AB.":
                results = []
                for j in range(k):
                    state, trace = replay(moves(op, m), m, k, j)
                    self.assertEqual(state[:3], (0, 0, 0))
                    self.assertEqual(trace, reference)
                    results.append(state[-1])
                tables[op] = bytes.maketrans(bytes(range(k)), bytes(results))
            for perm, code in found.items():
                output = bytes(range(k))
                for op in code.ljust(horizon, "."):
                    output = output.translate(tables[op])
                self.assertEqual(tuple(output), perm)

    def test_toffoli_versus_idle_full_replay(self):
        # Bits abc, with a and b controlling a flip of c.
        found = programs(8)
        code = found[(0, 1, 2, 3, 4, 5, 7, 6)]
        for m in (2, 3, 4, 6):
            for j in range(8):
                out, trace = replay(moves(code, m), m, 8, j)
                idle, baseline = replay(moves("."*len(code), m), m, 8, j)
                self.assertEqual(out, (0, 0, 0, j ^ int((j & 6) == 6)))
                self.assertEqual(idle, (0, 0, 0, j))
                self.assertEqual(trace, baseline)
                self.assertNotEqual(list(moves(code, m)), list(moves("."*len(code), m)))

    def test_every_gate_has_the_stated_inverse(self):
        for m, k in ((2, 2), (3, 8), (4, 5), (6, 7)):
            for s in product(range(m), range(m), range(m), range(k)):
                for i in range(2):
                    for c, inv in zip("ENWS", "WSEN"):
                        t = step(s, (i, c), m, k)
                        self.assertEqual(step(t, (i, inv), m, k), s)

    def test_shifting_the_input_inverts_advance(self):
        for m in (2, 3, 4, 6, 11):
            a = "E"+"N"*m+"W"+"S"*m
            for j in range(5):
                direct, x = replay([(0, c) for c in a], m, 5, j)
                shifted, y = replay([(0, c) for c in "E"+a+"W"], m, 5, j)
                self.assertEqual(x[-1][3], y[-1][3])
                self.assertEqual(direct, (0, 0, 0, (j+1) % 5))
                self.assertEqual(shifted, (0, 0, 0, (j-1) % 5))

    def test_other_plane_can_control_a_gate(self):
        for m in (2, 3, 6):
            pulse = [(1, c) for c in "ENWS"]
            undo = [(1, c) for c in "NESW"]
            active = pulse + [(0, "N")] + undo + [(0, "S")]
            for j in range(5):
                state, trace = replay(active, m, 5, j)
                self.assertEqual(state, (0, 0, 0, 1-j if j < 2 else j))
                self.assertEqual(trace[-1][3], 0)

    def test_reject_bad_inputs(self):
        for k in (0, 9):
            with self.assertRaises(ValueError):
                programs(k)
        for c, m in (("C", 3), ("A", 1)):
            with self.assertRaises(ValueError):
                list(moves(c, m))
