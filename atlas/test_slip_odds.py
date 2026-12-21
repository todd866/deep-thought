"""Count fastest crossings on the full five-site clock permutation."""
from itertools import product
import unittest
from atlas.test_slip_relays import advance
from atlas.test_slip_duplex import PREP


class Odds(unittest.TestCase):
    def test_exact_counts(self):
        for reverse, bit in product((False, True), (0, 1)):
            fault = int(bit != 1)
            t = 4 + (-fault if reverse else fault)
            timers = (1+reverse, (bit ^ reverse,))
            changed = visible = 0
            for tail in product(range(14), repeat=4):
                a = (2,)+tail, *timers
                b = (0,)+tail, *timers
                for _ in range(t):
                    self.assertEqual(a[0][-1], b[0][-1])
                    a = advance(*a, inverse=reverse)
                    b = advance(*b, inverse=reverse)
                changed += a[0][-1] != b[0][-1]
                visible += (a[0][-1] in PREP) != (b[0][-1] in PREP)
            self.assertEqual(changed, 14*8**3)
            self.assertEqual(visible, 8**4)
