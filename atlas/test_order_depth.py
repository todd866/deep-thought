"""Two reversible controls on regular polygons. A rotates, B reflects."""
from itertools import product
from math import gcd
import unittest


def outcome(word, n):
    # Compose x -> sign*x + shift on the right by each new control.
    sign, shift = 1, 0
    for letter in word:
        if letter == "A":
            shift = (shift + sign) % n
        else:
            sign = -sign
    return sign, shift


def deck(w, d):
    counts = {"": 1}
    for a in w:
        for p, number in list(counts.items()):
            if len(p) < d:
                counts[p+a] = counts.get(p+a, 0) + number
    return tuple(sorted(counts.items()))


class PolygonTests(unittest.TestCase):
    def test_exchange(self):
        # B is self-inverse. At level zero use A versus identity.
        for n in (3, 4, 5, 6, 8):
            u, v = "A", ""
            for k in range(7):
                self.assertEqual(deck(u, k), deck(v, k))
                self.assertEqual(outcome(v, n), (1, 0))
                self.assertEqual(outcome(u, n), (1, pow(2, k, n)))
                # Inverse of B followed algebraically by A^(2^k) is itself.
                tail = "B" + "A" * pow(2, k, n)
                u, v = u + "B" + v + tail, v + "B" + u + tail

    def test_polygon_decoder(self):
        for length in range(10):
            for w in product("AB", repeat=length):
                d = dict(deck(w, 5))
                for n in range(3, 18):
                    _, shift = outcome(w, n)
                    partial = 0
                    for k in range(1, 6):
                        partial += (-2)**(k-1) * d.get("B"*(k-1)+"A", 0)
                        self.assertEqual((shift-partial) % gcd(n, 2**k), 0)

    def test_common_record(self):
        for n in (3, 4, 5, 6, 8):
            u, v = "A", ""
            for k in range(1, 5):
                tail = "B" + "A" * pow(2, k-1, n)
                u, v = u + "B" + v + tail, v + "B" + u + tail
                size = n // gcd(n, 2**k)
                words = [u*i + v*(size-i) for i in range(size)]
                self.assertEqual(len({deck(w, k) for w in words}), 1)
                self.assertEqual(len({outcome(w, n) for w in words}), size)

    def test_square_decoder(self):
        for length in range(12):
            for w in product("AB", repeat=length):
                d = dict(deck(w, 2))
                self.assertEqual(outcome(w, 4),
                                 ((-1)**d.get("B", 0), (d.get("A", 0)-2*d.get("BA", 0)) % 4))

    def test_same_counts_different_programs(self):
        for n in (3, 4):
            self.assertEqual(deck("AB", 1), deck("BA", 1))
            self.assertNotEqual(outcome("AB", n), outcome("BA", n))


if __name__ == "__main__":
    unittest.main()
