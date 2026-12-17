from fractions import Fraction as F
from itertools import combinations, product
import unittest

if __package__:
    from . import square_record as game, square_scan as scan
else:
    import square_record as game, square_scan as scan


def experiment(gram):
    # Direct contraction of each winning outcome projector. All Gaussian
    # integer multiplications are by fourth roots of unity.
    scores = []
    for z in scan.SETTINGS:
        row = []
        for col in (1, 0, 2):
            values = []
            for r in (1, 2):
                total = 0
                for a, p in game.ROWS[r].items():
                    for b, q in game.COLS[col].items():
                        if a[col] == b[r]:
                            for x, y in product(range(4), repeat=2):
                                total += (p[x][y]*q[x][y]*gram[x][y]
                                          *1j**(z[y]-z[x]))
                assert total.imag == 0
                values.append(F(total.real)/64)
            assert values[0] == values[1]
            row.append(values[0])
        scores.append(row)
    return scores


class ScanTests(unittest.TestCase):
    def test_inverse_on_hermitian_basis(self):
        for edge, value in product(combinations(range(4), 2), (1, 1j)):
            g = [[int(x == y) for y in range(4)] for x in range(4)]
            i, j = edge
            g[i][j], g[j][i] = value, value.conjugate()
            self.assertEqual(scan.recover(experiment(g)), {
                (x, y): (g[x][y].real, g[x][y].imag)
                for x, y in combinations(range(4), 2)})

    def test_orthogonal_design(self):
        for mask in (1, 2, 3):
            d = scan.design(mask)
            for i, j in product(range(4), repeat=2):
                self.assertEqual(sum(r[i]*r[j] for r in d), 2*int(i == j))

    def test_same_baseline_distinct_records(self):
        # A pi/2 phase offset on branches 2 and 3 versus a copied bit.
        phase = (1, 1, 1j, 1j)
        pure = experiment([[a.conjugate()*b for b in phase] for a in phase])
        copied = experiment([[int(x//2 == y//2) for y in range(4)] for x in range(4)])
        self.assertEqual(pure[0], copied[0])
        for i, j in product(range(3), repeat=2):
            for p, q in product(game.ROWS[i].values(), game.COLS[j].values()):
                diff = sum(p[x][y]*q[x][y]*(phase[x].conjugate()*phase[y]
                           - int(x//2 == y//2)) for x, y in product(range(4), repeat=2))
                self.assertEqual(diff, 0)
        corrected = experiment([[1]*4 for _ in range(4)])
        self.assertEqual(corrected[0], [1, 1, 1])
        self.assertEqual(copied[0], [1, F(1, 2), F(1, 2)])
        self.assertEqual(scan.recover(pure)[0, 2], (0, 1))
        self.assertEqual(scan.recover(copied)[0, 2], (0, 0))
