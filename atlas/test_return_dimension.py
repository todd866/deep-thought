"""Exact rational checks of the two-step return witness for hidden dimension."""
from fractions import Fraction as Q
from itertools import product
from unittest import TestCase


def mat(rows):
    return [[Q(x) for x in row] for row in rows]


def zeros(rows, cols):
    return [[Q(0)] * cols for _ in range(rows)]


def add(x, y):
    return [[a + b for a, b in zip(r, s)] for r, s in zip(x, y)]


def sub(x, y):
    return [[a - b for a, b in zip(r, s)] for r, s in zip(x, y)]


def mul(x, y):
    if not x:
        return []
    if not y:
        return zeros(len(x), len(x))
    return [
        [sum((a * b for a, b in zip(row, col)), Q(0)) for col in zip(*y)]
        for row in x
    ]


def block(a, b, c, d):
    return [r + s for r, s in zip(a, b)] + [r + s for r, s in zip(c, d)]


def two_step_return(a, b, c, d):
    m = len(a)
    step = block(a, b, c, d)
    step2 = mul(step, step)
    return [row[:m] for row in step2[:m]]


def rank(matrix):
    rows = [[Q(x) for x in row] for row in matrix]
    if not rows or not rows[0]:
        return 0
    m, n = len(rows), len(rows[0])
    r = 0
    for col in range(n):
        pivot = next((i for i in range(r, m) if rows[i][col] != 0), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        pv = rows[r][col]
        for i in range(r + 1, m):
            factor = rows[i][col] / pv
            if factor:
                for j in range(col, n):
                    rows[i][j] -= factor * rows[r][j]
        r += 1
        if r == m:
            break
    return r


class ReturnDimension(TestCase):
    def check_witness(self, a, b, c, d):
        h = len(d)
        r = two_step_return(a, b, c, d)
        a2 = mul(a, a)
        bc = mul(b, c)
        self.assertEqual(r, add(a2, bc))
        excess = sub(r, a2)
        self.assertEqual(excess, bc)
        witness = rank(excess)
        self.assertLessEqual(witness, h)
        self.assertLessEqual(witness, len(a))
        return r, witness

    def test_two_step_formula_and_bound(self):
        for m, h in ((1, 0), (2, 0), (3, 0), (1, 1), (2, 1), (2, 2), (3, 1), (3, 2), (2, 3), (4, 2)):
            a = [[Q(i - j + 1, i + j + 2) for j in range(m)] for i in range(m)]
            b = [[Q(2 * i - j, i + j + 3) for j in range(h)] for i in range(m)]
            c = [[Q(i + 2 * j - 1, i + j + 2) for j in range(m)] for i in range(h)]
            d0 = zeros(h, h)
            d1 = [[Q(i - 2 * j + 1, i + j + 4) for j in range(h)] for i in range(h)]
            r0, _ = self.check_witness(a, b, c, d0)
            r1, _ = self.check_witness(a, b, c, d1)
            self.assertEqual(r0, r1)

        a = mat([[Q(1, 2), Q(-1, 3)], [Q(2, 5), Q(1, 4)]])
        d = mat([[Q(3, 7)]])
        vals = (Q(-1), Q(0), Q(1, 2))
        for b0, b1, c0, c1 in product(vals, repeat=4):
            self.check_witness(a, [[b0], [b1]], [[c0, c1]], d)

    def test_equality_with_swapped_coordinates_and_sign(self):
        for h in range(5):
            for m in (h, h + 1):
                if m == 0:
                    continue
                # Observable <-> hidden swap with sign: (x, y) -> (y, -x) on first h axes.
                a0 = zeros(m, m)
                b_swap = [[Q(1 if i == j else 0) for j in range(h)] for i in range(m)]
                c_swap = [[Q(-1 if i == j else 0) for j in range(m)] for i in range(h)]
                d0 = zeros(h, h)
                r, witness = self.check_witness(a0, b_swap, c_swap, d0)
                expected = [[Q(-1 if i == j < h else 0) for j in range(m)] for i in range(m)]
                self.assertEqual(r, expected)
                self.assertEqual(witness, h)

                # Reversed coordinate order with alternating signs and nonzero A, D.
                a = [[Q(i + 1, j + 2) for j in range(m)] for i in range(m)]
                b_perm = [
                    [Q((-1) ** j if i == h - 1 - j else 0) for j in range(h)]
                    for i in range(m)
                ]
                c_perm = [[Q(-1 if i == j else 0) for j in range(m)] for i in range(h)]
                d = [[Q(i - j, 3) for j in range(h)] for i in range(h)]
                _, witness_perm = self.check_witness(a, b_perm, c_perm, d)
                self.assertEqual(witness_perm, h)

    def test_nonzero_a_rank_r_overstates_hidden_dimension(self):
        # Nonzero A with h = 1 hidden coordinate: rank(R) = 2 > 1 = h, while rank(R - A^2) = 1.
        a = mat([[1, 0], [0, Q(1, 2)]])
        b = mat([[1], [0]])
        c = mat([[0, 1]])
        d = mat([[Q(1, 3)]])
        r, witness = self.check_witness(a, b, c, d)
        self.assertEqual(r, mat([[1, 1], [0, Q(1, 4)]]))
        self.assertEqual(rank(r), 2)
        self.assertGreater(rank(r), len(d))
        self.assertEqual(witness, 1)

        # Nonzero A with h = 0 hidden coordinates: rank(R) = 2 > 0 = h, while rank(R - A^2) = 0.
        a_no_hidden = mat([[1, Q(1, 2)], [0, Q(-1, 3)]])
        r0, witness0 = self.check_witness(a_no_hidden, [[], []], [], [])
        self.assertEqual(rank(r0), 2)
        self.assertGreater(rank(r0), 0)
        self.assertEqual(witness0, 0)

        # Cancellation control: rank(R) = 0 misses h = 1, while rank(R - A^2) = 1 detects it.
        r_cancel, witness_cancel = self.check_witness(
            mat([[Q(1, 2)]]), mat([[Q(1, 2)]]), mat([[Q(-1, 2)]]), mat([[1]])
        )
        self.assertEqual(r_cancel, mat([[0]]))
        self.assertEqual(rank(r_cancel), 0)
        self.assertEqual(witness_cancel, 1)

    def test_visible_amplification_boundary(self):
        # A reversible visible-only linear flow in two coordinates can
        # also compress one prepared direction then amplify it on return.
        for n in (1, 10, 1000):
            eps = Q(1, n)
            a = mat([[0, -n], [eps, 0]])
            r, witness = self.check_witness(a, [[], []], [], [])
            self.assertEqual(mul(a, mat([[1], [0]])), mat([[0], [eps]]))
            self.assertEqual(r, mat([[-1, 0], [0, -1]]))
            self.assertEqual(witness, 0)
            self.assertEqual(eps*n, 1)
