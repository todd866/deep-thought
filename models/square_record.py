"""Exact magic-square probabilities for reversible writes to another register.

The two Bell pairs form (1/2) sum_x |x,x>. A reversible XOR write adds a
tag f(x) to a blank register. Players cannot access that register during
play. The observables are those in Kumar et al., arXiv:2512.02284, Table 1.
All local projectors are stored multiplied by four, so the calculation
uses integer matrices and rational probabilities throughout.
"""
from collections import Counter
from fractions import Fraction
from itertools import product

BASIS = range(4)
QUESTIONS = range(3)
ID = ((1, 0), (0, 1))
X = ((0, 1), (1, 0))
Z = ((1, 0), (0, -1))
J = ((0, -1), (1, 0))  # -iY, so Y tensor Y = -(J tensor J)


def matrix(entry):
    return tuple(tuple(entry(i, j) for j in BASIS) for i in BASIS)


def tensor(a, b, sign=1):
    return matrix(lambda i, j: sign * a[i // 2][j // 2] * b[i % 2][j % 2])


def mul(a, b):
    return matrix(lambda i, j: sum(a[i][k] * b[k][j] for k in BASIS))


def scale(s, a):
    return matrix(lambda i, j: s * a[i][j])


ONE = tensor(ID, ID)
GRID = (
    (tensor(ID, Z), tensor(Z, ID), tensor(Z, Z)),
    (tensor(X, ID), tensor(ID, X), tensor(X, X)),
    (tensor(X, Z, -1), tensor(Z, X, -1), tensor(J, J, -1)),
)


def projectors(line, parity):
    def select(sign, op):
        return matrix(lambda i, j: ONE[i][j] + sign * op[i][j])

    return {(a, b, parity * a * b): mul(select(a, line[0]), select(b, line[1]))
            for a, b in product((-1, 1), repeat=2)}


ROWS = tuple(projectors(row, 1) for row in GRID)
COLS = tuple(projectors(col, -1) for col in zip(*GRID))


def write(tag, register=(0, 0, 0, 0)):
    """Environment labels after |x,r> -> |x, r XOR f(x)> on each branch."""
    if len(tag) != 4 or len(register) != 4 or any(
            type(x) is not int or x not in BASIS for x in (*tag, *register)):
        raise ValueError("each branch requires a two-bit label")
    return tuple(r ^ v for r, v in zip(register, tag))


def joint(tag, row, col):
    # Equal environment labels retain the corresponding cross term.
    # The Bell amplitudes give 1/4, and the two projectors give 1/16.
    return {(a, b): Fraction(sum(p[x][y] * q[x][y] for x in BASIS for y in BASIS
                                  if tag[x] == tag[y]), 64)
            for a, p in ROWS[row].items() for b, q in COLS[col].items()}


def scores(tag):
    return tuple(sum(w for (a, b), w in joint(tag, i, j).items() if a[j] == b[i])
                 for i in QUESTIONS for j in QUESTIONS)


def rate(tag):
    return sum(scores(tag)) / 9


def predicted(tag):
    return Fraction(20 + sum(v * v for v in Counter(tag).values()), 36)


def audit():
    histogram = Counter()
    for tag in product(BASIS, repeat=4):
        result = rate(write(tag))
        if result != predicted(tag):
            raise AssertionError((tag, result, predicted(tag)))
        histogram[result] += 1
    return histogram


if __name__ == "__main__":
    for score, count in sorted(audit().items()):
        print(f"{count:3} label maps give {score} with the specified measurements")
