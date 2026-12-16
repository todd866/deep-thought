"""Cross-check the envelope without using the mask construction as an upper bound."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import unittest

if __package__:
    from .square_cap import contribution, draws, optimum
    from .square_clock import answers
else:
    from square_cap import contribution, draws, optimum
    from square_clock import answers


def legal_means(limit, mass, parity):
    legal = [h for h in product((1, -1), repeat=3) if h[0]*h[1]*h[2] == parity]
    return {tuple(sum(n*s for n, s in zip(counts, col)) for col in zip(*legal))
            for counts in product(range(limit+1), repeat=4) if sum(counts) == mass}


def independent_max(limit, mass):
    # All integer distributions, including nonvertices. Bob can optimize
    # each column independently once the three Alice distributions are fixed.
    rows = legal_means(limit, mass, 1)
    cols = legal_means(limit, mass, -1)

    @lru_cache(None)
    def best(a, b, c):
        return max(a*x+b*y+c*z for x, y, z in cols)

    return F(max(sum(best(*col) for col in zip(*table))
                 for table in product(rows, repeat=3)), mass)


class CapTests(unittest.TestCase):
    def test_independent_local_search(self):
        for limit in (1, 2, 3):
            for mass in range(1, 4*limit+1):
                self.assertEqual(independent_max(limit, mass),
                                 contribution(F(limit), F(mass)), (limit, mass))

    def test_all_card_laws(self):
        for c in [F(i, 40) for i in range(10, 41)] + [F(1, 3), F(2, 7)]:
            for k in range(1, 5):
                p, cards, groups = optimum(c, k)
                self.assertLessEqual(len(groups), k)
                law = list(draws(cards, groups))
                self.assertEqual(sum(w for _, _, w in law), 1)
                score = F(0)
                for i, j in product(range(3), repeat=2):
                    left, right = Counter(), Counter()
                    for a, b, w in law:
                        row, col = answers(i, j, a, b)
                        self.assertEqual(sum(row)%2, 0)
                        self.assertEqual(sum(col)%2, 1)
                        left[row] += w
                        right[col] += w
                        if row[j] == col[i]:
                            score += w
                    self.assertLessEqual(max(left.values()), c)
                    self.assertLessEqual(max(right.values()), c)
                self.assertEqual(score/9, p, (c, k, groups))

    def test_all_seed_weight_splits_on_grid(self):
        # Dynamic program over all integer splits, independent of card partitions.
        for limit in range(6, 25):
            values = [contribution(F(limit), F(w)) for w in range(25)]
            best = values
            for k in range(1, 5):
                self.assertEqual((9+best[24]/24)/18, optimum(F(limit, 24), k)[0])
                best = [max(best[n-w]+values[w] for w in range(n+1)) for n in range(25)]

    def test_limits(self):
        for c, k in [(0, 1), (2, 1), (F(1, 4), 0)]:
            with self.assertRaises(ValueError):
                optimum(c, k)
        for k in range(1, 5):
            self.assertEqual(optimum(F(1, k), k)[0], F(8, 9))
