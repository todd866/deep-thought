"""Integer half-charge units avoid roundoff in exhaustive tests."""
from itertools import product
import unittest


class FlowClock(unittest.TestCase):
    def test_closed_schedules(self):
        # +2 writes one unit. Zero and negative values mark drain slots.
        for k in (1, 2, 3):
            saturated = 0
            for length in range(1, 7):
                for steps in product((2, 0, -1, -2, -3, -4, -6), repeat=length):
                    if sum(steps):
                        continue
                    pay4 = sum(4*(k*k+2*k) if x == 2 else -x*x for x in steps)
                    gap4 = 4*length*k*k - pay4
                    self.assertEqual(gap4, sum((x+2*k)**2 for x in steps if x <= 0))
                    if gap4 == 0:
                        saturated += 1
                        self.assertEqual(length % (k+1), 0)
                        for i in range(length+1):
                            self.assertEqual((sum(steps[:i])-2*i) % (2*(k+1)), 0)
            self.assertGreater(saturated, 0)

    def test_heat(self):
        for t in range(1, 6):
            for rates in product(range(5), repeat=t):
                d = sum(rates)
                excess = t*sum(v*v for v in rates)-d*d
                self.assertGreaterEqual(excess, 0)
                self.assertEqual(excess == 0, len(set(rates)) == 1)

    def test_delayed_display(self):
        stock = (0, 1, 2, 3, 4, 2, 0)
        held = (0, 1, 2, 3, 4, 4, 0)
        phases = [x % 3 for x in stock]
        self.assertEqual(phases, [i % 3 for i in range(7)])
        self.assertEqual(held[4], held[5])
        self.assertNotEqual(phases[4], phases[5])
        self.assertEqual(4*8-2*2**2, 6*4)

    def test_auxiliary_labels(self):
        for k in range(1, 10):
            for t in range(1, 20):
                start = t*k
                n = min(t, k+1)
                phases = [(start+j) % (k+1) for j in range(t)]
                self.assertEqual(len(set(phases)), n)
                self.assertEqual(phases, [(start+j%n) % (k+1) for j in range(t)])


if __name__ == "__main__":
    unittest.main()
