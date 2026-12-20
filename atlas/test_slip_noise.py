"""Bounded zero-sum noise stability for wrapped three-link slip memory."""
from fractions import Fraction as F
from itertools import permutations, product
from unittest import TestCase

from atlas.test_slip_schedule import START, e01, e02, par

C = F(19, 10)
HALF = F(1, 2)
NOISES = tuple(permutations((F(1, 116), F(0), F(-1, 116))))
BIAS = (F(1, 115), F(-1, 230), F(-1, 230))


def wrap(x):
    return [v - 1 if v > HALF else (v + 1 if v < -HALF else v) for v in x]


def post_write_states():
    lr = e02(C, e01(C, START))
    return (([lr[0] - 1, lr[1], lr[2]], 0), (par(C, par(C, START)), 1))


class SlipNoiseTest(TestCase):
    def test_post_write_states(self):
        lr = e02(C, e01(C, START))
        self.assertGreater(lr[0], HALF)
        (w0, s0), (w1, s1) = post_write_states()
        self.assertEqual(w0, wrap(lr))
        for state, winding in ((w0, s0), (w1, s1)):
            self.assertEqual(sum(state), winding)
            self.assertTrue(all(abs(v) < HALF for v in state))

    def test_four_step_bounded_noise_retains_winding(self):
        self.assertEqual(len(NOISES), 6)
        self.assertTrue(all(sum(d) == 0 for d in NOISES))
        for init, winding in post_write_states():
            for seq in product(NOISES, repeat=4):
                x = init
                for d in seq:
                    y = par(C, x)
                    self.assertTrue(all(abs(v) < HALF for v in y))
                    x = [u + du for u, du in zip(y, d)]
                    self.assertTrue(all(abs(v) < HALF for v in x))
                    self.assertEqual(sum(wrap(x)), winding)

    def test_slightly_larger_positive_z_bias_crosses(self):
        self.assertEqual(sum(BIAS), 0)
        x = par(C, par(C, START))
        cross = None
        for step in range(1, 20):
            x = [u + du for u, du in zip(par(C, x), BIAS)]
            self.assertEqual(sum(x), 1)
            if x[0] > HALF:
                cross = step
                break
            self.assertTrue(all(abs(v) < HALF for v in x))
        self.assertEqual(cross, 5)
        wrapped = wrap(x)
        self.assertEqual(sum(wrapped), 0)
        self.assertTrue(all(abs(v) < HALF for v in wrapped))

    def test_critical_gap(self):
        x, _ = post_write_states()[1]
        gap = HALF - x[0]
        for _ in range(50):
            x = [u + d for u, d in zip(par(C, x), (F(1,116), F(-1,232), F(-1,232)))]
            gap *= F(19,58)
            self.assertEqual(HALF - x[0], gap)
            self.assertGreater(gap, 0)
            self.assertEqual(sum(wrap(x)), 1)
