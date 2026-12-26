"""Exhaust all integer partitions, including redundant and mixed-base clocks."""
from math import gcd, lcm, prod
import unittest


def partitions(cost, floor=1):
    if not cost:
        yield ()
    for i in range(floor, cost+1):
        for tail in partitions(cost-i, i):
            yield (i,)+tail


def slots(bank):
    period = lcm(*bank)
    return period // gcd(2, period)


def direct(bank):
    seen = set()
    for d in range(lcm(*bank)+1):
        stamp = tuple((2*d+1) % m for m in bank)
        if stamp in seen:
            return d
        seen.add(stamp)
    raise AssertionError(bank)


def base(n):
    for p in range(2, n+1):
        if n % p == 0:
            while n % p == 0:
                n //= p
            return p if n == 1 else None
    return None


class Bank(unittest.TestCase):
    def test_all_minima(self):
        best_slots = 1
        for cost in range(1, 25):
            current = best_slots
            for bank in partitions(cost):
                s = slots(bank)
                self.assertEqual(s, direct(bank))
                if s > best_slots:
                    bases = [base(m) for m in bank]
                    self.assertTrue(min(bank) >= 3)
                    self.assertNotIn(None, bases)
                    self.assertEqual(len(set(bases)), len(bank))
                current = max(current, s)
            best_slots = current

    def test_even(self):
        banks = [b for cost in range(20) for b in partitions(cost)]
        self.assertEqual(max(slots(b) for b in banks if all(n%2 for n in b)), 165)
        self.assertEqual([b for b in banks if slots(b)>165], [(3,4,5,7)])
        self.assertEqual(direct((3,4,5,7)), 210)
        self.assertEqual(max(slots(b) for b in banks if sum(b)<19), 105)

    def test_controls(self):
        self.assertEqual(slots((3,5)), slots((15,)))
        self.assertEqual(prod((3,5)), prod((15,)))
        self.assertEqual(slots((2,3)), slots((3,)))
        # A transient helps on a single gap, then fails on repeated launches.
        f = (1,2,3,4,2)
        def hits(x):
            row = []
            for _ in range(4):
                row.append(f[x])
                x = f[f[x]]
            return len(set(row))
        self.assertEqual(hits(0), 4)
        self.assertEqual(hits(2), 3)


if __name__ == '__main__':
    unittest.main()
