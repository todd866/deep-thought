"""Finite controls for the bilateral-shift example. No wraparound in the merge."""
from math import cos, sin, pi, sqrt, hypot, atan2
import unittest


def apply_word(state, word):
    x = list(state)
    angle = pi*sqrt(2)
    for step in word:
        if abs(step) == 1:
            x = x[step:] + x[:step]
        else:
            assert abs(step) == 2
            c, s = cos(angle), sin(angle) * (step//2)
            x[0], x[1] = c*x[0] - s*x[1], s*x[0] + c*x[1]
    return x


def concentrate(state):
    # This constructs a witness word. The universal search enumerates all words.
    word = []
    x = list(state)
    for i in reversed(range(len(x)-1)):
        goal = -atan2(x[i+1], x[i])
        k = min(range(256), key=lambda j: abs(sin((j*pi*sqrt(2)-goal)/2)))
        part = [1]*i + [2]*k + [-1]*i
        x = apply_word(x, part)
        word.extend(part)
    return word


class Mixing(unittest.TestCase):
    def test_shift_and_control(self):
        for n in (17, 32, 64):
            state = [(-1)**i / sqrt(n) for i in range(n)]
            self.assertAlmostEqual(hypot(*state), 1)
            self.assertLess(max(abs(apply_word(state, [1]*i)[0]) for i in range(n)), .25)
            word = concentrate(state)
            out = apply_word(state, word)
            self.assertGreater(out[0], .99)
            recovered = apply_word(out, [-k for k in reversed(word)])
            self.assertLess(hypot(*(a-b for a, b in zip(state, recovered))), 1e-10)

    def test_noncommuting_is_insufficient(self):
        # Coordinate permutations also fail to commute, but preserve peak size.
        v = [1, 2, 3, 4]
        swap = lambda x: [x[1], x[0], *x[2:]]
        a, b = swap(apply_word(v, [1])), apply_word(swap(v), [1])
        self.assertNotEqual(a, b)
        self.assertEqual(max(map(abs, a)), max(map(abs, b)))


if __name__ == "__main__":
    unittest.main()
