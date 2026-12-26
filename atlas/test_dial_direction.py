"""Independent enumeration of two offset half-turn sensors."""
import unittest


class DialDirection(unittest.TestCase):
    def test_ordered_pairs(self):
        for n in range(2, 41):
            for m in range(1, n // 2 + 1):
                dial = [(x < n, (x - m) % (2*n) < n) for x in range(2*n)]
                for d in range(1, n + 1):
                    pairs = list(zip(dial, dial[d:] + dial[:d]))
                    reverse = {(v, u) for u, v in pairs}
                    ambiguous = sum(u != v and (u, v) in reverse for u, v in pairs)
                    self.assertEqual(ambiguous, 2*(max(0, d-m) + max(0, d-(n-m))))
                    self.assertEqual(ambiguous == 0, d <= m)
                    if d <= m:
                        self.assertEqual(sum(u != v for u, v in pairs), 4*d)
                        self.assertTrue(all(u == v or v == (not u[1], u[0]) for u, v in pairs))
                for i, offset in enumerate((0, m)):
                    for x, bits in enumerate(dial):
                        self.assertEqual(bits[i], dial[(2*offset+n-1-x) % (2*n)][i])


if __name__ == "__main__":
    unittest.main()
