"""Exact row contraction and private phase bounds. Small matrices only."""
from fractions import Fraction
from math import prod, sqrt


def determinant(rows):
    a = [list(map(Fraction,row)) for row in rows]
    n = len(a)
    if not n or any(len(r) != n for r in a):
        raise ValueError("expected a nonempty square matrix")
    sign = 1
    for j in range(n):
        if not a[j][j]:
            i = next((i for i in range(j+1,n) if a[i][j]),None)
            if i is None:
                return Fraction(0)
            a[j],a[i] = a[i],a[j]
            sign *= -1
        for i in range(j+1,n):
            if a[i][j]:
                ratio = a[i][j]/a[j][j]
                for k in range(j,n):
                    a[i][k] -= ratio*a[j][k]
    return sign*prod(a[i][i] for i in range(n))


def contract(rows, *, allow_loss=False):
    """Return the unique endpoint from straightening rows in index order."""
    a = [list(map(Fraction,row)) for row in rows]
    det = determinant(a)
    for row in a:
        mass = sum(row)
        if min(row) < 0 or mass > 1 or (mass < 1 and not allow_loss):
            raise ValueError("invalid row mass")
    if abs(det) <= Fraction(1,4):
        raise ValueError("requires |det| > 1/4")
    sign = 1 if det > 0 else -1
    n = len(a)
    permutation = []
    for i in range(n):
        choices = []
        for j in range(n):
            a[i] = [int(j == k) for k in range(n)]
            if sign*determinant(a) > Fraction(1,4):
                choices.append(j)
        if len(choices) != 1:
            raise ArithmeticError("unique replacement failed")
        permutation.append(choices[0])
        a[i] = [int(choices[0] == k) for k in range(n)]
    return tuple(permutation)


def scalar_cap(d,m):
    if any(type(x) is not int or x < 1 for x in (d,m)):
        raise ValueError("positive dimensions and horizon required")
    return 2.**(-m)/sqrt(d)
