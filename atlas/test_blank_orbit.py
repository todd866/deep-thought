"""Independent enumeration of finite reversible readers at a recurrent display."""
from fractions import Fraction
from itertools import permutations, product
import unittest


def orbit(update):
    states = []
    x = 0
    while x not in states:
        states.append(x)
        x = update[x]
    assert x == 0
    return states


def error(guess, states, branch):
    return Fraction(sum(guess[x] != branch for x in states), len(states))


def best(m, r):
    # Each fixed guess table permits independent choices of lap permutations.
    cycles = [orbit(p) for p in permutations(range(m))]
    return min(max(min(error(g, s, a) for s in cycles) for a in range(r))
               for g in product(range(r), repeat=m))


def reader(r, k):
    guess = [0] + [b for b in range(1, r) for _ in range(k)]
    for b in range(r):
        update = list(range(len(guess)))
        cycle = [0] + [i for i in range(1, len(guess)) if guess[i] == b]
        for i, j in zip(cycle, cycle[1:] + cycle[:1]):
            update[i] = j
        yield guess, update


class BlankOrbit(unittest.TestCase):
    def test_all_guess_tables_and_permutations(self):
        for r in range(2, 5):
            for m in range(1, 6):
                self.assertEqual(best(m, r), Fraction(1, 1 + (m - 1) // (r - 1)))

    def test_attainment(self):
        for r in (1, 2, 3, 8):
            for k in (0, 1, 9, 99):
                m = 1 + (r-1)*k
                for a, (guess, update) in enumerate(reader(r, k)):
                    self.assertEqual(sorted(update), list(range(m)))
                    states = orbit(update)
                    self.assertEqual(error(guess, states, a),
                                     Fraction(int(a != 0), k + 1))

    def test_recurrence_after_training(self):
        for m in range(1, 7):
            for update in permutations(range(m)):
                x = 0
                since_blank = 0
                for _ in range(4*m):
                    since_blank = 0 if x == 0 else since_blank + 1
                    self.assertLess(since_blank, m)
                    x = update[x]
