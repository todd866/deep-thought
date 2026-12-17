"""Decode a four-branch Gram matrix from two sets of full reply laws."""
from fractions import Fraction as F

# In the second setting the first bit gets i, the second gets (3+4i)/5.
PHASE = ((1, 0), (F(3, 5), F(4, 5)), (0, 1), (-F(4, 5), F(3, 5)))


def projections(laws):
    """laws[col] is the conditional joint distribution on row 1, column col."""
    result = {}
    for col, edges in enumerate((((0, 2), (1, 3)), ((0, 1), (2, 3)), ((0, 3), (1, 2)))):
        law = laws[col]
        if any(v < 0 for v in law.values()) or sum(map(F, law.values())) != 1:
            raise ValueError("expected normalized nonnegative rational probabilities")
        for j, edge in enumerate(edges):
            result[edge] = sum(F(p)*a[col]*(b[1]+(2*j-1)*b[2])
                               for (a, b), p in law.items())
    return result


def recover(blank, rotated):
    before, after = projections(blank), projections(rotated)
    return from_projections(before, after)


def from_projections(before, after):
    result = {}
    for (x, y), real in before.items():
        a, b = PHASE[x]
        c, d = PHASE[y]
        result[x, y] = real, ((a*c+b*d)*real-after[x, y])/(a*d-b*c)
    return result
