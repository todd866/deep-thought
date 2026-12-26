from itertools import product
import unittest

def edges(seq): return [(seq[i], seq[(i + 1) % len(seq)]) for i in range(len(seq))]
def strict(a, b): return (a & b) == a and a != b

def analyze(seq, B):
    m, full, es = len(seq), (1 << B) - 1, edges(seq)
    G = sum(strict(a, b) for a, b in es)
    D = B * m - (B + 1) * G
    slacks = [
        (b.bit_count() - a.bit_count() - 1) if strict(a, b)
        else (B + b.bit_count() - a.bit_count())
        for a, b in es
    ]
    bad = sum(
        not (((a & b) == a and b.bit_count() == a.bit_count() + 1) or (a == full and b == 0))
        for a, b in es
    )
    return G, D, slacks, bad

class TestCyclicSubsets(unittest.TestCase):
    def test_margin_boundary_ties(self):
        seq = (0, 1, 3, 1)
        g, d, _, _ = analyze(seq, 2)
        self.assertEqual(2*d, len(seq))
        self.assertEqual(g, analyze(seq[::-1], 2)[0])

    def test_exhaustive(self):
        for B in (1, 2, 3):
            sat = 0
            for m in range(1, 6):
                for seq in product(range(1 << B), repeat=m):
                    G, D, slacks, bad = analyze(seq, B)
                    G_rev = sum(strict(a, b) for a, b in edges(seq[::-1]))
                    self.assertTrue(D >= 0 and min(slacks) >= 0)
                    self.assertEqual(D, sum(slacks))
                    self.assertEqual(D == 0, bad == 0)
                    self.assertLessEqual(bad, D)
                    if D == 0:
                        sat += 1
                        self.assertEqual((m % (B + 1), G_rev), (0, m // (B + 1)))
                    self.assertGreaterEqual((B + 1) * (G - G_rev), (B - 1) * m - 2 * D)
            self.assertGreater(sat, 0)

    def test_b1_orientation_tie(self):
        seq = (0, 1)
        G, D, _, _ = analyze(seq, 1)
        G_rev, D_rev, _, _ = analyze(seq[::-1], 1)
        self.assertEqual((D, D_rev, G, G_rev), (0, 0, 1, 1))

    def test_changing_addition_order_periodic_rank(self):
        B, seq = 2, (0, 1, 3, 0, 2, 3)
        G, D, _, bad = analyze(seq, B)
        G_rev = sum(strict(a, b) for a, b in edges(seq[::-1]))
        self.assertEqual((D, bad, G, G_rev), (0, 0, 4, 2))
        self.assertEqual([s.bit_count() for s in seq], [0, 1, 2, 0, 1, 2])
        added = [b ^ a for a, b in edges(seq) if strict(a, b)]
        self.assertEqual((added[:B], added[B:]), ([1, 2], [2, 1]))

if __name__ == "__main__":
    unittest.main()
