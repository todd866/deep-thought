"""Compare the active-stack formula with the original register permutations."""
import unittest
from itertools import product

from test_hidden_queue import write, finish


class FixedRegister(unittest.TestCase):
    def test_identical_streams(self):
        for n in range(1, 11):
            seen = set()
            for bits in product(range(2), repeat=n-1):
                ops = "AZ" + "".join(("AZR", "RAZ")[b] for b in bits) + "R"
                self.assertEqual(ops.replace("R", ""), "AZ"*n)
                self.assertEqual(ops.count("R"), n)
                self.assertEqual(tuple(int(c == "R") for c in ops[2:-1:3]), bits)
                q, s = [], (0,)*(n+2)
                for op in ops:
                    if op == "R":
                        self.assertEqual(s[0], 0)
                        q.remove(1)
                        s = finish(s, 1, s[0])
                    else:
                        self.assertLess(len(q), n+2)
                        q.append(int(op == "A"))
                        s = write(s, q[-1])
                    self.assertFalse(any(s[len(q):]))
                    self.assertEqual(sum(q) % 2, sum(s) % 2)
                self.assertEqual(q, [0]*n)
                seen.add(s[:n])
            self.assertEqual(seen, {v for v in product(range(2), repeat=n) if sum(v)%2 == 0})

    def test_all_messages(self):
        for n in range(1, 11):
            seen = set()
            for bits in product(range(2), repeat=n-1):
                ops = "A" + "".join(("AZR", "ZRA")[b] for b in bits) + "ZR"
                self.assertEqual([ops.count(c) for c in "AZR"], [n]*3)
                q, s = [], (0,)*(n+1)
                for op in ops:
                    if op == "R":
                        self.assertEqual(s[0], 0)
                        q.remove(1)
                        s = finish(s, 1, s[0])
                    else:
                        self.assertLess(len(q), n+1)
                        q.append(int(op == "A"))
                        s = write(s, q[-1])
                    self.assertFalse(any(s[len(q):]))
                    self.assertEqual(sum(q) % 2, sum(s) % 2)
                self.assertEqual(q, [0]*n)
                expected = [1]
                for b in bits:
                    expected[0] ^= b
                    expected.insert(0, b)
                expected[0] ^= 1
                self.assertEqual(s, tuple(expected + [0]))
                self.assertEqual(tuple(int(c == "R") for c in ops[2:-2:3]), bits)
                seen.add(s[:-1])
            self.assertEqual(seen, {v for v in product(range(2), repeat=n) if sum(v)%2 == 0})


if __name__ == "__main__":
    unittest.main()
