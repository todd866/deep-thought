"""Expand hidden commands into an autonomous finite permutation."""
import math
import unittest

if __package__:
    from .test_autonomous_tick import step_coupled
    from .test_silent_counter import build_words, subseq_dp
else:
    from test_autonomous_tick import step_coupled
    from test_silent_counter import build_words, subseq_dp


class Machine:
    def __init__(self, n, r, d):
        self.n, self.r, self.d = n, r, d
        self.z = pow(r-1, d, n)
        tick, pause = build_words(n, r, d)
        assert len(tick) == len(pause)
        # Function composition evaluates the last letter first.
        self.tapes = (pause[::-1], tick[::-1])
        self.width = len(tick) + 1

    def move(self, state):
        x, bit, j = state
        if j == self.width - 1:
            return x, bit ^ (x == 0), 0
        letter = self.tapes[bit][j]
        return (x+1 if letter == "A" else self.r*x) % self.n, bit, j+1

    def back(self, state):
        x, bit, j = state
        if j == 0:
            return x, bit ^ (x == 0), self.width - 1
        letter = self.tapes[bit][j-1]
        return (x-1 if letter == "A" else pow(self.r, -1, self.n)*x) % self.n, bit, j-1

    def archive(self, state, rounds):
        archive, elapsed = [], None
        for _ in range(rounds):
            for _ in range(self.width):
                _, bit, j = state
                symbol = self.tapes[bit][j] if j < self.width-1 else "F"
                elapsed = subseq_dp(symbol, self.d, elapsed)
                state = self.move(state)
            archive.append(elapsed)
        return state, archive


class MachineTest(unittest.TestCase):
    def test_all_states(self):
        for n in range(2, 16):
            for r in range(1, n):
                if math.gcd(n, r) != 1:
                    continue
                for d in (1, 2, 3):
                    device = Machine(n, r, d)
                    for b in range(2):
                        for x in range(n):
                            s = (x, b, 0)
                            for _ in range(device.width):
                                self.assertEqual(device.back(device.move(s)), s)
                                self.assertEqual(device.move(device.back(s)), s)
                                s = device.move(s)
                            self.assertEqual(s, (*step_coupled(x, b, n, device.z), 0))

    def test_boundary_archive_including_feedback_symbol(self):
        for n, r, d in [(15, 4, 2), (7, 2, 3), (15, 11, 2), (8, 3, 2)]:
            device = Machine(n, r, d)
            z = device.z
            rounds = n//math.gcd(n, z) + 1
            first, other = (z, 1, 0), (z, 0, 0)
            s = first
            for _ in range(rounds*device.width - 1):
                s = device.move(s)
                self.assertNotEqual(s, first)
            self.assertEqual(device.move(s), first)
            end1, a = device.archive(first, rounds)
            end2, b = device.archive(other, rounds)
            self.assertEqual((end1, end2), (first, other))
            self.assertEqual(a, b)
            self.assertNotEqual(device.tapes[0], device.tapes[1])


if __name__ == "__main__":
    unittest.main()
