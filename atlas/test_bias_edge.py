"""Exact Fraction checks for shallow two-sign decisions vs one strong sign."""
from fractions import Fraction as Q
from itertools import product
import unittest


def read_plus(s, true_plus):
    """Probability the reported sign is positive."""
    return ((Q(1) + s) / 2) if true_plus else ((Q(1) - s) / 2)


def two_sign_probs(s, rule):
    """Conditional probability rule outputs 1 under true positive / negative."""
    pp = read_plus(s, True)
    pm = read_plus(s, False)
    p_out = q_out = Q(0)
    for r1, r2 in product((0, 1), repeat=2):
        if not rule(r1, r2):
            continue
        p_pair = (pp if r1 else Q(1) - pp) * (pp if r2 else Q(1) - pp)
        q_pair = (pm if r1 else Q(1) - pm) * (pm if r2 else Q(1) - pm)
        p_out += p_pair
        q_out += q_pair
    return p_out, q_out


def decoder_probs(S, p_out, q_out):
    """Randomised decoder after one sign with bias S matching both conditionals."""
    return (
        ((Q(1) + S) * p_out - (Q(1) - S) * q_out) / (2 * S),
        ((Q(1) + S) * q_out - (Q(1) - S) * p_out) / (2 * S),
    )


def decisions(s):
    for table in product((0, 1), repeat=4):
        yield two_sign_probs(s, lambda a, b: table[2*a+b])


def accuracy(prior, p, q):
    return prior*p + (1-prior)*(1-q)


class BiasEdge(unittest.TestCase):
    def test_all_rules(self):
        for i in range(11):
            s = Q(i, 10)
            pairs = list(decisions(s))
            for j in range(1, 21):
                S = Q(j, 20)
                feasible = True
                for p, q in pairs:
                    a, b = decoder_probs(S, p, q)
                    feasible &= 0 <= a <= 1 and 0 <= b <= 1
                    for state, expected in ((True, p), (False, q)):
                        r = read_plus(S, state)
                        self.assertEqual(r*a + (1-r)*b, expected)
                self.assertEqual(feasible, 2*s <= S*(1+s*s), (s, S))

    def test_reversal(self):
        s, S = Q(1, 2), Q(3, 4)
        early = list(decisions(s))
        late = [(a*read_plus(S, True)+b*read_plus(S, False),
                 a*read_plus(S, False)+b*read_plus(S, True))
                for a, b in product((0, 1), repeat=2)]
        for prior, e, l in [(Q(1, 8), Q(57, 64), Q(7, 8)), (Q(1, 2), Q(3, 4), Q(7, 8))]:
            self.assertEqual(max(accuracy(prior, *r) for r in early), e)
            self.assertEqual(max(accuracy(prior, *r) for r in late), l)
        self.assertEqual(accuracy(Q(1, 8), *two_sign_probs(s, lambda a, b: a and b)), Q(57, 64))
