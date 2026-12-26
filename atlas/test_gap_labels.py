from itertools import permutations
from math import prod
import unittest
from test_gap_bank import partitions, slots


def digits(x, bases):
    out = []
    for b in bases:
        x, r = divmod(x, b)
        out.append(r)
    return tuple(out)


class GapLabels(unittest.TestCase):
    def test_mixed_radix(self):
        for bases in [(2,), (2,2), (2,3,5), (3,)*5]:
            m = prod(bases)
            for t in range(2*m):
                stamps = {digits(((t+2*d+1) % (2*m))//2, bases) for d in range(m)}
                self.assertEqual(len(stamps), m)

    def test_local_ternary(self):
        for k in range(1, 6):
            m = 3**k
            lengths = [3**i for i in range(1, k+1)]
            for t in range(m):
                stamps = {tuple(((t+2*d+1) % n)//(n//3) for n in lengths)
                          for d in range(m)}
                self.assertEqual(len(stamps), m)
            self.assertEqual(sum(lengths), (3*m-3)//2)

    def test_all_two_trit_encodings(self):
        # Each column takes all three values. Its period divides 9.
        best = 18
        for p in permutations(range(9)):
            a = 3 if all(p[i]%3 == p[i+3]%3 for i in range(6)) else 9
            b = 3 if all(p[i]//3 == p[i+3]//3 for i in range(6)) else 9
            best = min(best, a+b)
        self.assertEqual(best, 12)

    def test_budgets(self):
        for target, full, readout in [(210,19,15), (243,21,15)]:
            banks = [b for n in range(full+1) for b in partitions(n)]
            self.assertEqual(min(sum(b) for b in banks if slots(b)>=target), full)
            self.assertEqual(min(sum(b) for b in banks if prod(b)>=target), readout)
            if target == 243:
                self.assertEqual([b for b in banks if sum(b)==15 and prod(b)>=target], [(3,)*5])


if __name__ == '__main__':
    unittest.main()
