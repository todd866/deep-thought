"""Independent finite checks of autonomous control and its phase cost."""
from itertools import product
import unittest

from atlas.test_age_mirror import involutions
from atlas.test_switch_word import compile_word


def variants(word):
    return {w[i:]+w[:i] for w in (word, word[::-1]) for i in range(len(word))}


def enumerate_costs(alphabet, limit):
    # Any designated state can be named zero. Include both fixed and swapped ports.
    best = {}
    for size in range(1, limit+1):
        states = tuple(range(size))
        maps = list(involutions(states))
        for k in maps:
            emissions = [v for v in product(alphabet, repeat=size)
                         if all(v[i] == v[k[i]] for i in states)]
            for j in maps:
                phase = 0
                path = []
                for _ in range(limit):
                    path.append(phase)
                    phase = j[k[phase]]
                    if phase == 0:
                        for v in emissions:
                            word = "".join(v[i] for i in path)
                            best.setdefault(word, size)
    return best


class AutoMirror(unittest.TestCase):
    def test_exhaustive_cost(self):
        for alphabet, limit in (("AB", 5), ("ABC", 4)):
            expected = {}
            for n in range(1, limit+1):
                for letters in product(alphabet, repeat=n):
                    word = "".join(letters)
                    size = len(variants(word))
                    if size <= limit:
                        expected[word] = size
            self.assertEqual(enumerate_costs(alphabet, limit), expected)

    def test_closed_device(self):
        for n in range(2, 7):
            for letters in product("ABC", repeat=n):
                word = "".join(letters)
                if word == word[::-1]:
                    continue
                b, u = compile_word(word)
                windows = variants(word)
                def gate(z):
                    x, y = z
                    return u[y[0]][x], y[0]+y[:0:-1]
                def mirror(z):
                    x, y = z
                    return b[x], y[::-1]
                for z in product(b, windows):
                    for f in (gate, mirror):
                        self.assertNotEqual(f(z), z)
                        self.assertEqual(f(f(z)), z)
                initial = ((0, 0), word)
                z = initial
                for lap in range(2):
                    for c in word:
                        self.assertEqual(z[1][0], c)
                        z = mirror(gate(z))
                    self.assertEqual(z, ((1-lap, 0), word))
                    self.assertNotEqual(z, mirror(initial))

    def test_phase_and_direction(self):
        self.assertEqual([len(variants(w)) for w in ("AAB", "ABA", "ABC", "ABCABC")],
                         [3, 3, 6, 6])
        self.assertEqual(variants("AAB"), variants("ABA"))
        w = "ABCA"
        self.assertEqual(w[0], w[-1])
        self.assertNotEqual(w, w[::-1])

    def test_same_wiring_different_start_phase(self):
        b, u = compile_word("AAB")
        for y, target in (("AAB", (1, 0)), ("ABA", (0, 0)), ("BAA", (1, 0))):
            initial = y
            x = (0, 0)
            for _ in range(3):
                x, y = b[u[y[0]][x]], y[1:] + y[:1]
            self.assertEqual((x, y), (target, initial))
