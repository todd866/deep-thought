from itertools import product, permutations
import unittest


def check(u, v, start, laps, period=60):
    """Use a single decoder dictionary shared by all timing schedules."""
    seen = {}
    for offsets in product((0,1), repeat=laps):
        x = start
        for j, a in enumerate(offsets):
            for t in range(period):
                if seen.setdefault((t,x),j) != j:
                    return False
                x = (v if a <= t < a+2 else u)[x]
    return True


class Packing(unittest.TestCase):
    def test_four_laps(self):
        u, v = (0,2,3,4,5,1), (1,0,3,2,5,4)
        self.assertTrue(check(u,v,1,4))
        self.assertFalse(check(u,v,1,5))

    def test_three_laps(self):
        self.assertTrue(check((1,2,3,4,0),(1,0,4,3,2),0,3))
        for u,v in product(permutations(range(4)), repeat=2):
            self.assertFalse(check(u,v,0,3))

    def test_two_laps(self):
        self.assertTrue(check((1,2,0),(0,2,1),0,2))
        for u,v in product(permutations(range(2)), repeat=2):
            self.assertFalse(check(u,v,0,2))


if __name__ == '__main__':
    unittest.main()
