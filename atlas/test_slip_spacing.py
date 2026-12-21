"""Exact arithmetic on lifted displacements, in thirds of a turn."""
import unittest


def schedule(length, i):
    k = length - 1 - i % length
    return 2**k * (-1)**(i+k)


class SlipSpacing(unittest.TestCase):
    def test_blocks(self):
        for length in range(1, 33):
            a = [schedule(length, i) for i in range(4*length+1)]
            self.assertEqual(max(map(abs, a)), 2**(length-1))
            for i, (x, y) in enumerate(zip(a, a[1:])):
                self.assertEqual((x-(-1)**i) % 3, 0)
                self.assertEqual((x-2*y) % 3, 0)
                self.assertEqual(x != 2*y, (i+1) % length == 0)
                if x != 2*y:
                    self.assertEqual(abs(x-2*y), 2**length-(-1)**length)

    def test_minimum_mean(self):
        # Dynamic programming over every allowed endpoint lift in the box.
        for bound in range(1, 17):
            cost = {x: 0 for x in range(-bound, bound+1) if x % 3 == 1}
            for i in range(1, 49):
                cost = {y: min(w+abs(x-2*y)//3 for x, w in cost.items())
                        for y in range(-bound, bound+1) if (y-(-1)**i) % 3 == 0}
                self.assertGreaterEqual(2*min(cost.values()), i+1-bound)
                if bound == 2 and i % 2 == 0:
                    self.assertEqual(2*min(cost.values()), i)
