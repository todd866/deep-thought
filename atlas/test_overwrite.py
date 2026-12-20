"""Reversible finite-register overwrite: exact to depth n, fails at n+1."""
from itertools import product
import unittest


def swap0(sym, cmd):
    return cmd if sym == 0 else (0 if sym == cmd else sym)


def step(state, cmd):
    return (swap0(state[-1], cmd),) + state[:-1]


def unstep(state, cmd):
    return state[1:] + (swap0(state[0], cmd),)


def run(state, cmds):
    for cmd in cmds:
        state = step(state, cmd)
    return state


class OverwriteTests(unittest.TestCase):
    def test_step_bijection(self):
        for m in range(2, 5):
            for n in range(1, 6):
                states = set(product(range(m), repeat=n))
                for p in range(m):
                    self.assertEqual({step(s, p) for s in states}, states)
                    self.assertTrue(all(unstep(step(s, p), p) == s for s in states))

    def test_horizon_and_failure(self):
        for m in range(2, 5):
            for n in range(1, 6):
                zeros = (0,) * n
                reach = {zeros}
                self.assertEqual(len(reach), m**0)
                for k in range(1, n + 1):
                    trans = [(step(s, p), p) for s in reach for p in range(m)]
                    self.assertTrue(all(t[0] == p for t, p in trans))
                    reach = {t for t, _ in trans}
                    self.assertEqual(len(reach), m**k)
                after = [(step(s, p), p) for s in reach for p in range(m)]
                self.assertEqual(len({t for t, _ in after}), m**n)
                self.assertLess(len({t for t, _ in after}), m ** (n + 1))
                self.assertEqual(sum(t[0] != p for t, p in after), (m - 1) * m**n)
                w0, w1 = (0,) * (n + 1), (1,) + (0,) * (n - 1) + (1,)
                self.assertEqual(run(zeros, w0), run(zeros, w1))
                self.assertNotEqual(run(zeros, w1)[0], w1[-1])


if __name__ == "__main__":
    unittest.main()
