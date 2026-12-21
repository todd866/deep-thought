"""Independent exact solutions of the pinned ring recurrence."""
from fractions import Fraction as F
from unittest import TestCase


def response(n, q):
    size = 2*n
    return [(q**j+q**(size-j))/(2*(1+q**size)) for j in range(size)]


class Static(TestCase):
    def test_balance_and_obstruction(self):
        c = F(1, 192)
        stop = c/(2*(1+2*c))
        self.assertEqual(2*stop**2, F(1, 75272))
        sides = set()
        for n in (2, 3, 6, 11, 32, 64):
            for q in (F(1, 1000), F(1, 200), F(1, 100), F(1, 3), F(4, 5), F(99, 100)):
                h = response(n, q)
                pin = (1-q)**2/q
                self.assertEqual(h[0], F(1, 2))
                for j in range(1, len(h)):
                    l, r = h[j-1], h[(j+1) % len(h)]
                    self.assertEqual((2+pin)*h[j], l+r)
                    self.assertGreater(max(l, r), h[j])
                total = sum(h[1:])
                self.assertEqual(pin*total, 1-h[1]-h[-1])
                sides.add(total >= c)
                if total >= c:
                    self.assertGreaterEqual(min(h[1], h[-1]), stop)
                    self.assertGreaterEqual(sum(x*x for x in h[1:]), 2*stop**2)
        self.assertEqual(sides, {False, True})

    def test_size_witness(self):
        # a=1, b=4. Compare the proven margins, no large arrays needed.
        n = 2_000_000
        self.assertLess(F(484, 41*n+66), F(1, 150544))
        self.assertLess(F(1, 150544), F(1, 75272))

    def test_zero_pinning_breaks_order(self):
        h = [F(1, 2)]*8
        self.assertTrue(all(2*h[i] == h[i-1]+h[(i+1) % 8] for i in range(8)))
        self.assertFalse(any(x > h[1] for x in h))
