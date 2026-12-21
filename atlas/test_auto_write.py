"""Test the closed device and timing bounds against explicit cyclic sequences."""
import unittest
from itertools import product

from atlas.test_fold_write import update


class AutoWrite(unittest.TestCase):
    def test_stationary_word_frequency(self):
        for length in range(1, 10):
            for row in product("01", repeat=length):
                cyclic = "".join(row)*13
                for a, h in product(range(1,7), repeat=2):
                    starts = sum(cyclic.startswith("1"*a+"0"*h, i)
                                 for i in range(length))
                    self.assertLessEqual(starts*(a+h), length)
                    if length == a+h and row == tuple("1"*a+"0"*h):
                        self.assertEqual(starts, 1)

    def test_joint_permutation_and_return(self):
        for n in range(3, 16):
            for a in range(1, n//2+1):
                for h in range(1, 9):
                    table = {(q,x): ((q+1) % (a+h), update(n,a,x,q<a))
                             for q in range(a+h) for x in range(n)}
                    self.assertEqual(set(table), set(table.values()))
                    for x in range(a):
                        state = (0,x)
                        for i in range(1, len(table)+1):
                            state = table[state]
                            if a <= i <= a+h:
                                self.assertGreaterEqual(state[1], a)
                            if state == (0,x):
                                self.assertGreater(i, a+h)
                                break
                        else:
                            self.fail("missing return")

    def test_prepared_pulse(self):
        for n in range(3, 21):
            for a in range(1, n//2+1):
                for x in range(a):
                    q = 0
                    for _ in range(200):
                        x = update(n,a,x,0 <= q < a)
                        q += 1
                        if q >= a:
                            self.assertGreaterEqual(x,a)

    def test_irreversible_timer_counterexample(self):
        # A two-state latch emits one pulse followed by any number of zeros.
        f = [1,1]
        x = 0
        row = []
        for _ in range(100):
            row.append(x == 0)
            x = f[x]
        self.assertEqual(row, [True]+[False]*99)
        self.assertLess(len(set(f)), len(f))
