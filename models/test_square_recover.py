"""Compare the strategy with the original grid and verify masking."""
from collections import Counter
from itertools import product
import unittest

if __package__:
    from . import square_recover as game
    from . import square_record as fixed
else:
    import square_recover as game
    import square_record as fixed


class RecoverTests(unittest.TestCase):
    def test_all_writes(self):
        for tag in product(range(4), repeat=4):
            k, pairing = game.best_matching(tag)
            self.assertEqual(sorted(x for pair in pairing for x in pair), list(range(4)))
            # Disjoint pairs of equal labels within each class.
            self.assertEqual(k, sum(n // 2 for n in Counter(tag).values()))
            if len(set(tag)) == 4:
                self.assertEqual(k, 0)
            elif len(set(tag)) > 1:
                self.assertGreater(k, 0)
                self.assertLess(fixed.rate(tag), 8 / 9)
        self.assertEqual(game.census(), {0: 24, 1: 192, 2: 40})

    def test_mask_preserves_score_and_local_laws(self):
        for i, j, a, b in product(range(3), range(3), range(2), range(2)):
            row, col = game.replies(i, j, a, b)
            win = i == 2 or j == 2 or (a ^ b) == (i == j == 1)
            rows, cols = Counter(), Counter()
            for mask in game.masks():
                r = tuple(bit ^ mask[i][k] for k, bit in enumerate(row))
                c = tuple(bit ^ mask[k][j] for k, bit in enumerate(col))
                self.assertEqual(sum(r) % 2, 0)
                self.assertEqual(sum(c) % 2, 1)
                self.assertEqual(r[j] == c[i], win)
                rows[r] += 1
                cols[c] += 1
            self.assertEqual(sorted(rows.values()), [4] * 4)
            self.assertEqual(sorted(cols.values()), [4] * 4)

    def test_cycle_on_bell_pair(self):
        from math import cos, pi, sqrt
        total = 0
        for i, j in product(range(3), repeat=2):
            corr = cos((2*i - 2*j - 1)*pi/6)
            for a, b in product(range(2), repeat=2):
                row, col = game.cycle_replies(i, j, a, b)
                self.assertEqual(sum(row) % 2, 0)
                self.assertEqual(sum(col) % 2, 1)
                if row[j] == col[i]:
                    total += (1 + (-1)**(a+b)*corr)/4
        self.assertAlmostEqual(total / 9, 2/3 + sqrt(3)/6)
        self.assertGreater(total / 9, game.score(2))

    def test_block_correlations_directly(self):
        # Density matrix supported on |00>,|11>. Trace rho(A tensor B)
        # by contracting the four surviving entries, including phases.
        for z in (0, 1, -1, 0.3 + 0.4j, 1j):
            r = abs(z)
            t = (1 + r*r)**0.5
            # Off-diagonal entry rho[00,11] = z/2.
            x, zz = ((0, 1), (1, 0)), ((1, 0), (0, -1))
            total = 5
            for i, j in product(range(2), repeat=2):
                a = (zz, x)[i]
                off = ((-1)**j) * z / t
                b = ((1/t, off), (off.conjugate(), -1/t))
                rho = ((0.5, z/2), (z.conjugate()/2, 0.5))
                corr = sum(rho[k][l] * a[l][k] * b[l][k]
                           for k, l in product(range(2), repeat=2))
                self.assertAlmostEqual(corr.imag, 0)
                total += (1 + (-1)**(i*j) * corr.real) / 2
            self.assertAlmostEqual(total / 9, (7 + t) / 9)


if __name__ == "__main__":
    unittest.main()
