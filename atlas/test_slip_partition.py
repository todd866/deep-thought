"""Integer cross-checks for independent groups, including arbitrary mixes."""
from unittest import TestCase


def joint(n):
    return 3*n*((5**n + 2**n - 1)//2**n)


class PartitionTest(TestCase):
    def test_mixed_groups(self):
        # Minimise products of the proven lower bounds over ordered
        # compositions. The true label minima could be higher.
        lower = [1]
        best = {(0, 0): 1}
        for n in range(1, 81):
            lower.append((5*lower[-1]+1)//2)
            self.assertGreaterEqual(5*lower[n]*2**n, 6*5**n)
            for g in range(1, n+1):
                cost = best[n, g] = min(lower[s]*best[n-s, g-1]
                                        for s in range(1, n-g+2)
                                        if (n-s, g-1) in best)
                self.assertGreaterEqual(cost*2**n*5**g, 6**g*5**n)
                self.assertGreaterEqual(cost*2**n, 2**(g//4)*5**n)
                if g >= 4*((n-1).bit_length()+4):
                    self.assertGreater(cost, 2*joint(n))

    def test_fixed_caps(self):
        for cap in range(1, 41):
            n = max(56, 4*cap)*cap+1
            g = (n+cap-1)//cap
            self.assertGreater(2**(g//4)*5**n, 2*joint(n)*2**n)

    def test_1024(self):
        self.assertEqual((joint(1024)-1).bit_length(), 1366)
        for g in (46, 47):
            self.assertEqual(6**g*5**1024 > 5**g*2**(1366+1024), g == 47)
        self.assertLess(46*22, 1024)
