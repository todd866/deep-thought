"""Check finite output certificates directly against controller orbits."""
from itertools import product
import unittest

from atlas.test_age_mirror import involutions


def forced(sample, m):
    r = (m - 1) // 2
    return {i for i in range(r, r + m)
            if sample[i-r:i+r+1] != sample[i-r:i+r+1][::-1]}


def run(word):
    m = len(word)
    length = m + 2*((m-1)//2)
    state = word
    record = ""
    changes = set()
    for i in range(length):
        record += state[0]
        reflected = state[0] + state[:0:-1]
        if reflected != state:
            changes.add(i)
        state = reflected[::-1]
    return record, changes


class HiddenMotion(unittest.TestCase):
    def test_all_short_words(self):
        for m in range(1, 9):
            r = (m-1)//2
            for letters in product("ABC", repeat=m):
                word = "".join(letters)
                sample, moves = run(word)
                self.assertEqual(sample, (word*2)[:m+2*r])
                self.assertEqual(forced(sample, m), moves & set(range(r, r+m)))

    def test_arbitrary_controllers_without_return(self):
        witnessed = False
        for size in range(1, 5):
            states = tuple(range(size))
            maps = list(involutions(states))
            for k, j in product(maps, repeat=2):
                for output in product("AB", repeat=size):
                    if any(output[k[x]] != output[x] for x in states):
                        continue
                    path = [0]
                    for _ in range(13):
                        path.append(j[k[path[-1]]])
                    sample = "".join(output[x] for x in path)
                    moves = {i for i, x in enumerate(path) if x != k[x]}
                    for m in range(1, 8):
                        certificate = forced(sample, m)
                        self.assertLessEqual(certificate, moves)
                        if path[m] != 0 and certificate:
                            witnessed = True
        self.assertTrue(witnessed)

    def test_hidden_motion_can_exceed_bound(self):
        # The tape stores a direction bit and flips it at every midpoint.
        for word, bound in (("AAAA", 0), ("ABAB", 0), ("AAB", 2),
                            ("ABC", 3), ("ABBA", 4), ("AABCBA", 4)):
            sample, _ = run(word)
            self.assertEqual(len(forced(sample, len(word))), bound)
            state = (word, False)
            for letter in sample:
                window, bit = state
                self.assertEqual(window[0], letter)
                gate = (window[0] + window[:0:-1], not bit)
                self.assertNotEqual(gate, state)
                state = (gate[0][::-1], not gate[1])
                self.assertFalse(state[1])
