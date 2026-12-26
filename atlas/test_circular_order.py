from collections import defaultdict
from itertools import product
import math
import unittest


def build_trace(bits):
    return "00" + "".join("100" if bit else "001" for bit in bits) + "1"


def min_rotation(seq):
    return min(seq[i:] + seq[:i] for i in range(len(seq)))


def burnside_necklaces(n):
    return sum(1 << math.gcd(n, k) for k in range(n)) // n


class TestCircularTraceNecklaces(unittest.TestCase):
    def test_exhaust_n_1_to_11(self):

        for n in range(1, 12):
            trace_classes = defaultdict(list)
            necklace_classes = defaultdict(list)

            for b in product((0, 1), repeat=n - 1):
                trace_classes[min_rotation(build_trace(b))].append(b)
                necklace_classes[min_rotation((1,) + b)].append(b)

            trace_partition = {frozenset(g) for g in trace_classes.values()}
            necklace_partition = {frozenset(g) for g in necklace_classes.values()}
            expected_count = burnside_necklaces(n) - 1

            self.assertEqual(trace_partition, necklace_partition, f"n={n}")
            self.assertEqual(len(trace_classes), expected_count, f"n={n}")
            self.assertEqual(max(map(len, trace_classes.values())), max(1, n-1))
            lookup = {build_trace(b): (1,) + b for g in trace_partition for b in g}
            for trace, word in lookup.items():
                for t in range(3*n):
                    k, offset = divmod(t, 3)
                    rotated = word[k:] + word[:k]
                    expected = rotated if offset == 0 and rotated[0] else None
                    self.assertEqual(lookup.get(trace[t:] + trace[:t]), expected)
                stabilizer = sum(word[i:] + word[:i] == word for i in range(n))
                self.assertEqual(len(trace_classes[min_rotation(trace)]) * stabilizer, sum(word))

    def test_forty(self):
        self.assertEqual(burnside_necklaces(40)-1, 27487816991)


if __name__ == "__main__":
    unittest.main()
