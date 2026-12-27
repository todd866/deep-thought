import unittest
from itertools import product
from math import gcd
from random import Random

from atlas.area_planes import read, split_four
from atlas.loop_area import geometry


def moves(i, word):
    return tuple((i, m) for m in word)


def independent_area(word, d):
    return sum(geometry("".join(c for j, c in word if j == i)) for i in range(d))


class AreaPlanesTests(unittest.TestCase):
    def test_every_closed_six_step_walk_in_two_planes(self):
        alphabet = tuple(product(range(2), "ENWS"))
        count = 0
        for word in product(alphabet, repeat=6):
            if any(word.count((i, a)) != word.count((i, b))
                   for i in range(2) for a, b in ("EW", "NS")):
                continue
            count += 1
            area = independent_area(word, 2)
            for m in (1, 2, 3, 4, 6):
                self.assertEqual(read(word, m, (0, 0, 0)), (0, 0, area % m))
            self.assertEqual(split_four(word, (0,)*5), (0, 0, 0, 0, area % 4))
        self.assertEqual(count, 5120)

    def test_interleaved_squares_and_retracing(self):
        rng = Random(73)
        for d, m in ((3, 4), (5, 6), (10, 3), (12, 12)):
            for _ in range(80):
                word = [step for i in range(d) for step in moves(i, "ENWS"*3)]
                rng.shuffle(word)
                area = independent_area(word, d)
                start = tuple(rng.randrange(m) for _ in range(d+1))
                self.assertEqual(read(word, m, start), (*start[:-1], (start[-1]+area) % m))
                back = [(i, dict(zip("ENWS", "WSEN"))[c]) for i, c in reversed(word)]
                self.assertEqual(read(word + back, m, start), start)
                self.assertEqual(split_four(word, (0,)*(2*d+1)), (0,)*(2*d)+(area % 4,))

    def test_same_clock_every_state_both_encodings(self):
        square = [moves(i, "ENWS") for i in range(2)]
        for meter, states in (
            (lambda w, s: read(w, 4, s), list(product(range(4), repeat=3))),
            (split_four, [(*bits, a) for bits in product(range(2), repeat=4) for a in range(4)]),
        ):
            self.assertEqual(len(states), 64)
            for s in states:
                for k in range(1, 5):
                    want = (*s[:-1], (s[-1]+k) % 4)
                    for w in square:
                        self.assertEqual(meter(w*k, s), want)
                        self.assertEqual(want == s, k == 4)
                self.assertEqual(meter(square[0]+moves(1, "NESW"), s), s)
        # Same closed paths, different displacements invisible at the origin.
        self.assertNotEqual(read(moves(0, "EE"), 4, (0,)*3), (0,)*3)
        self.assertEqual(split_four(moves(0, "EE"), (0,)*5), (0,)*5)

    def test_commutation_uses_the_sum(self):
        for m in (2, 3, 4, 6):
            for u, v, x, y in product(range(m), repeat=4):
                h = moves(0, "E"*u) + moves(1, "E"*v)
                k = moves(0, "N"*x) + moves(1, "N"*y)
                self.assertEqual(read(h+k, m, (0,)*3) == read(k+h, m, (0,)*3),
                                 (u*x+v*y) % m == 0)

    def test_identical_copies_can_erase_the_signal(self):
        for m, copies in ((6, 2), (4, 4), (6, 5), (12, 8)):
            period = m // gcd(m, copies)
            for n in range(2*m):
                w = tuple((i, c) for c in "ENWS"*n for i in range(copies))
                self.assertEqual(read(w, m, (0,)*(copies+1))[-1] == 0, n % period == 0)

    def test_invalid_inputs(self):
        for w, m in (((), 0), (moves(-1, "N"), 4), (moves(0, "?"), 4)):
            with self.assertRaises(ValueError):
                read(w, m, (0, 0))
        with self.assertRaises(ValueError):
            split_four((), (0, 0))
