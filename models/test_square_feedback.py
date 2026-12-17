from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from . import square_feedback as policy, square_precision_floor as floor
else:
    import square_feedback as policy, square_precision_floor as floor


def mixture(l, r, weights):
    entries = [floor.information(l, r, (test,)) for test in floor.BINARY+floor.MIDDLE]
    return tuple(sum(w*v for w, v in zip(weights, col)) for col in zip(*entries))


class FeedbackTests(unittest.TestCase):
    def test_design_and_bound(self):
        grid = [F(j, 12) for j in range(-11, 12)] + [F(999999, 1000000)]
        for l, r in product(grid, repeat=2):
            w = policy.design(l, r)
            self.assertEqual(sum(w), 1)
            self.assertGreaterEqual(min(w), 0)
            a, b, c = mixture(l, r, w)
            full, _, other = floor.information(l, r, floor.FULL)
            self.assertEqual(b, 0)
            self.assertGreaterEqual(min(a/full, c/other), F(2, 5))
            x, y = max(abs(l), abs(r)), min(abs(l), abs(r))
            self.assertEqual(a/full, c/other)
            if y*(1+3*x) <= 1-x:
                self.assertEqual(a/full, 1/(2+x*(x+y*y)/((1+x)*(1-y*y))))
            else:
                self.assertEqual(a/full, 1/(1+1/(1+x)+1/(1+y)))

    def test_pilot_and_rounding(self):
        for plus, minus in product(range(9), repeat=2):
            plan = policy.schedule(8, plus, minus, 127)
            self.assertEqual(sum(count for _, count in plan), 127)
            self.assertTrue(all(count >= 0 for _, count in plan))
        plan = policy.schedule(8, 6, 2, 5)
        self.assertEqual([n for _, n in plan], [0, 2, 0, 0, 2, 1])
        self.assertEqual(policy.design(-1, 1), (F(1, 2), 0, 0, F(1, 2), 0, 0))

    def test_transcript_score_identity(self):
        # Differentiate each path likelihood directly, with one pilot per test.
        l, r = F(-2, 3), F(1, 4)
        for dl, dr in ((1, 0), (0, 1), (1, -1)):
            direct = expected = mass = F(0)
            for bits in product((0, 1), repeat=5):
                tail = policy.schedule(1, bits[0], bits[1], 3)
                codes = floor.MIDDLE + tuple(code for code, n in tail for _ in range(n))
                prob, derivative, conditional = F(1), F(0), F(0)
                for bit, code in zip(bits, codes, strict=True):
                    use = [int(b == bit) for b in code]
                    x, y = use[0]-use[1], use[2]-use[3]
                    p = (sum(use)+x*l+y*r)/4
                    derivative = derivative*p + prob*F(x*dl+y*dr, 4)
                    prob *= p
                    a, b, c = floor.information(l, r, (code,))
                    conditional += a*dl**2+2*b*dl*dr+c*dr**2
                mass += prob
                direct += derivative**2/prob
                expected += prob*conditional
            self.assertEqual(mass, 1)
            self.assertEqual(direct, expected)

    def test_upper_witness_all_binary_codes(self):
        l = F(999999, 1000000)
        full, _, other = floor.information(l, 0, floor.FULL)
        for code in product(range(2), repeat=4):
            a, _, c = floor.information(l, 0, (code,))
            self.assertLessEqual(a/full+F(3, 2)*c/other, 1+F(1, 500000))
