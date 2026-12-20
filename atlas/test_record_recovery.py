"""Compare direct optimal decisions against the disturbance-only formula."""
from collections import defaultdict
from fractions import Fraction as Q
from unittest import TestCase


def parity(x):
    return x.bit_count() & 1


def accuracy(n, law):
    table = defaultdict(lambda: [Q(0), Q(0)])
    errors = defaultdict(lambda: [Q(0), Q(0)])
    for (e, cue), mass in law.items():
        errors[cue][parity(e)] += mass
        for x in range(2**n):
            table[x ^ e, cue][parity(x)] += mass / 2**n
    return sum(map(max, table.values())), sum(map(max, errors.values()))


class Recovery(TestCase):
    def check_law(self, n, law, expected):
        self.assertEqual(sum(law.values()), 1)
        self.assertEqual(accuracy(n, law), (expected, expected))

    def test_independent_errors(self):
        for n in range(1, 5):
            for i in range(21):
                p = Q(i, 20)
                law = {(e, 0): p**e.bit_count() * (1-p)**(n-e.bit_count())
                       for e in range(2**n)}
                self.check_law(n, law, (1 + abs(1-2*p)**n) / 2)

    def test_correlated_masks_with_cue(self):
        for n in range(1, 5):
            for i in range(11):
                p = Q(i, 10)
                # One uniform odd mask or no error, with a noisy reversal flag.
                odd = [e for e in range(2**n) if parity(e)]
                law = {(e, c): (p if c != parity(e) else 1-p) / (2 * (len(odd) if e else 1))
                       for e in [0] + odd for c in (0, 1)}
                self.check_law(n, law, max(p, 1-p))
            self.check_law(n, {(e, 0): Q(1, len(odd)) for e in odd}, 1)

    def test_return(self):
        for i in range(21):
            t = Q(i, 20)
            pairs = {(a, b): (t if a == b else 1-t)/2 for a in (0, 1) for b in (0, 1)}
            for mask, expected in ((lambda a, b: a, Q(1, 2)), (lambda a, b: b, Q(1, 2)),
                                   (lambda a, b: a ^ b, max(t, 1-t))):
                law = defaultdict(Q)
                for pair, mass in pairs.items():
                    law[mask(*pair), 0] += mass
                self.check_law(3, law, expected)

    def test_independent_stages_with_cues(self):
        # A cue sometimes reveals the disturbance, otherwise it is blank.
        for r in (Q(0), Q(1, 2), Q(4, 5), Q(1)):
            for s in (Q(0), Q(1, 3), Q(4, 5), Q(1)):
                law = defaultdict(Q)
                for a in (0, 1):
                    for b in (0, 1):
                        for c, p in ((a, r), (None, 1-r)):
                            for d, q in ((b, s), (None, 1-s)):
                                law[a ^ b, (c, d)] += p*q/4
                self.check_law(3, law, (1 + r*s)/2)
