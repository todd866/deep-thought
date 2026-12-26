"""Integer counts for a stationary uniform cycle, including sharp examples."""
from itertools import permutations, product
import unittest


def first_return(source, updates, marked):
    state, memory = source, 0
    for t in range(1, len(updates)*len(updates[0])+1):
        memory = updates[state][memory]
        state = (state+1) % len(updates)
        if state in marked and memory == 0:
            return t
    raise AssertionError("joint orbit failed to return")


class Recurrence(unittest.TestCase):
    def test_all_small_cycles(self):
        for k in range(1, 4):
            for length in range(1, 5):
                for updates in product(permutations(range(k)), repeat=length):
                    for mask in range(1, 2**length):
                        marked = {i for i in range(length) if mask >> i & 1}
                        times = [first_return(i, updates, marked) for i in marked]
                        self.assertLessEqual(sum(times), length*k)

    def test_sharp(self):
        for k in range(1, 12):
            for length in range(1, 19):
                advance = tuple((i+1) % k for i in range(k))
                updates = [advance] + [tuple(range(k))]*(length-1)
                self.assertEqual(first_return(0, updates, {0}), k*length)

    def test_long_individual_wait(self):
        # Half the starts marked, mean return 2, worst return grows with length.
        for n in (3, 9, 50, 1000):
            marked = set(range(n))
            times = [first_return(i, [(0,)]*(2*n), marked) for i in marked]
            self.assertEqual(sum(times), 2*n)
            self.assertEqual(max(times), n+1)


if __name__ == '__main__':
    unittest.main()
