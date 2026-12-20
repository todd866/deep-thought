"""Enumerate transcripts and invert the replacement channel over rationals."""
from fractions import Fraction as Q
from unittest import TestCase
from atlas.test_many_signs import channel, invert


def transcripts(profile, n, mode):
    def visit(m, left, history, p):
        if not left:
            yield history, p
            return
        if mode == 'branch':
            move = left > 1 and history and history[-1] == 0
        else:
            move = m < mode
        if move:
            yield from visit(m+1, left-1, history+(-1,), p)
        else:
            for y in range(n):
                col = [v*channel(Q(profile[m]), n, y, i) for i, v in enumerate(p)]
                yield from visit(m, left-1, history+(y,), col)
    return dict(visit(0, len(profile), (), [Q(1)]*n))


class PeakSensor(TestCase):
    def check_decoder(self, n, H, records):
        rows = [Q(0)]*n
        valid = True
        for p in records.values():
            k = invert(H, n, p)
            valid &= min(k) >= 0
            for i in range(n):
                rows[i] += k[i]
                self.assertEqual(sum(channel(H, n, y, i)*k[y] for y in range(n)), p[i])
        self.assertEqual(rows, [Q(1)]*n)
        return valid

    def test_all_transcripts(self):
        for n in (3, 4):
            for profile in [(3, 4, 5, 6), (2, 4, 16, 256), (2, 10, 3, 2)]:
                costs = [Q(r)**(len(profile)-m) for m, r in enumerate(profile)]
                H = max(costs)
                for mode in [0, 1, 2, 3, 'branch']:
                    records = transcripts(profile, n, mode)
                    self.assertTrue(self.check_decoder(n, H, records))
                    if mode == 'branch':
                        self.assertEqual({-1 in x for x in records}, {True, False})
                    elif costs[mode] == H:
                        self.assertFalse(self.check_decoder(n, H-Q(1, 2), records))
