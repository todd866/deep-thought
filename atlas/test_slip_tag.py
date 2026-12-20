"""One-bit environment tag decoding across delayed noisy ring holds."""
from fractions import Fraction as F
from math import floor
from unittest import TestCase

from atlas.test_slip_schedule import START, e01, e02, par

LEFT, RIGHT = e01(F(9, 5), START), e02(F(9, 5), START)
TARGET = [F(3, 7), F(2, 7), F(2, 7)]

def scale(n):
    return F(2, 21) * F(7, 10) ** n

def run(state, kicks):
    for d in kicks:
        state = [u + v for u, v in zip(par(F(3, 2), state), d)]
    return state

def env_tag(kicks):
    h = F(0)
    for d in kicks:
        h = F(7, 10) * h + d[1] - d[2]
    return h, floor(h / (2 * scale(len(kicks)))) % 2

def decode_right(state, n, tag):
    s = scale(n)
    return floor((state[1] - state[2] + s) / (2 * s)) % 2 != tag

class SlipTagTest(TestCase):
    def test_negative_and_exact_boundary_offsets(self):
        self.assertEqual(env_tag(()), (F(0), 0))
        self.assertEqual((decode_right(LEFT, 0, 0), decode_right(RIGHT, 0, 0)), (False, True))
        pre_kick = (F(1, 50), F(-3, 100), F(1, 100))
        for n in (1, 2, 4):
            s, pre = scale(n), [pre_kick] * (n - 1)
            h_pre, _ = env_tag(pre)
            for k in range(-3, 4):
                for off, exp in ((-s, (k - 1) % 2), (-s / 5, (k - 1) % 2), (F(0), k % 2), (s / 5, k % 2)):
                    g = 2 * k * s + off - F(7, 10) * h_pre
                    kicks = pre + [(F(0), g / 2, -g / 2)]
                    h, tag = env_tag(kicks)
                    self.assertEqual((h, tag), (2 * k * s + off, exp))
                    l, r = run(LEFT, kicks), run(RIGHT, kicks)
                    self.assertEqual((l[0], sum(l), sum(r)), (r[0], 1, 1))
                    self.assertEqual((l[1] - l[2], r[1] - r[2]), (h - s, h + s))
                    self.assertEqual((decode_right(l, n, tag), decode_right(r, n, tag)), (False, True))

    def test_opposite_kicks_identical_final_state(self):
        for n in range(1, 11):
            a = F(7, 10) ** n
            e = a / (70 * (1 - a))
            pos, neg = [(F(0), e, -e)] * n, [(F(0), -e, e)] * n
            l, r = run(LEFT, pos), run(RIGHT, neg)
            (hl, tl), (hr, tr) = env_tag(pos), env_tag(neg)
            self.assertEqual((l, r), (TARGET, TARGET))
            self.assertEqual((hl, hr, tl, tr), (scale(n), -scale(n), 0, 1))
            self.assertEqual((decode_right(l, n, tl), decode_right(r, n, tr)), (False, True))
            self.assertEqual((decode_right(run(LEFT, neg), n, tr), decode_right(run(RIGHT, pos), n, tl)), (False, True))

    def test_trit_edges(self):
        tiny = F(1, 100000)
        for k in range(-12, 13):
            for u in (F(2*k, 3), F(2*k, 3)-tiny, F(2*k+1, 3)):
                tag = floor(3*u/2) % 3
                for bit in (0, 1):
                    for error in (-F(1,6)+tiny, F(0), F(1,6)-tiny):
                        y = u + bit + error
                        decoded = floor(y+F(1,6)-F(2*tag,3)) % 2
                        self.assertEqual(decoded, bit)

    def test_reachable_interval(self):
        for k in range(101):
            u = F(k, 50)
            t = u * scale(8)
            kicks = [(0, 0, 0)] * 7 + [(0, t, -t)]
            self.assertLessEqual(t, F(1,30))
            for bit, seed in enumerate((LEFT, RIGHT)):
                z, x, y = run(seed, kicks)
                self.assertEqual(z, F(3,7))
                self.assertEqual((x-y+scale(8))/(2*scale(8)), u+bit)
