import unittest
from itertools import product

from atlas.loop_area import geometry, one_square, read, reverse, rotations, square_outputs


class LoopAreaTests(unittest.TestCase):
    def test_all_closed_words_through_eight(self):
        checked = 0
        for n in range(0, 9, 2):
            for letters in product("ENWS", repeat=n):
                if letters.count("N") != letters.count("S") or letters.count("E") != letters.count("W"):
                    continue
                w = "".join(letters)
                area = geometry(w)
                checked += 1
                for m in (1, 2, 3, 4, 6):
                    self.assertEqual(read(w, m), (0, area % m))
                    self.assertEqual(read(w, m, (m-1, m-1)), (m-1, (m-1+area) % m))
                    self.assertEqual(read(reverse(w), m), (0, -area % m))
        self.assertEqual(checked, 1+4+36+400+4900)

    def test_corner_independence_and_hidden_direction(self):
        for m in (2, 3, 5, 6):
            for start in product(range(m), repeat=2):
                state = start
                for n in range(1, 2*m+1):
                    for w in rotations("ENWS"):
                        self.assertEqual(read(w, m, state), (start[0], (start[1]+n) % m))
                    state = read("ENWS", m, state)
                    self.assertEqual(state == start, n % m == 0)
        forward, backward = "ENWS", "NESW"
        lamp = lambda w: read(w, 3)[1] == 0
        self.assertEqual(lamp(forward), lamp(backward))
        self.assertFalse(lamp(forward + forward))
        self.assertTrue(lamp(backward + forward))

    def test_balanced_counts_and_cancelled_area(self):
        a, b = "EENNWWSS", "ENWSENWS"
        self.assertEqual(sorted(a), sorted(b))
        self.assertEqual((geometry(a), geometry(b)), (4, 2))
        self.assertEqual(read(a + reverse(a), 7), (0, 0))
        self.assertEqual(geometry(a + reverse(b)), 2)

    def test_weaker_single_square(self):
        for n in range(1, 5):
            self.assertIsNone(one_square(n))
        east = tuple((x+1) % 5 for x in range(5))
        north = tuple(2*x % 5 for x in range(5))
        self.assertEqual(square_outputs(east, north), ({1, 3}, {2, 4}))
        self.assertIsNotNone(one_square(5))

    def test_invalid_inputs(self):
        with self.assertRaises(ValueError):
            read("", 0)
        with self.assertRaises(ValueError):
            read("Q", 3)
        with self.assertRaises(ValueError):
            geometry("NES")
        with self.assertRaises(ValueError):
            square_outputs((1, 1), (0, 1))
