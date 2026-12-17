"""Four local phase settings. Each input row gives wins by XOR mask 1, 2, 3."""
from fractions import Fraction as F

SETTINGS = ((0, 0, 0, 0), (0, 0, 1, 3), (0, 1, 0, 3), (0, 1, 1, 2))


def pairs(mask):
    return [(x, x ^ mask) for x in range(4) if x < (x ^ mask)]


def design(mask):
    # Real part of i**k times an overlap, in (real, imaginary) coordinates.
    axes = ((1, 0), (0, -1), (-1, 0), (0, 1))
    return [sum((axes[(z[y]-z[x]) % 4] for x, y in pairs(mask)), ())
            for z in SETTINGS]


def recover(scores):
    """Return upper Gram entries as rational (real, imaginary) pairs.

    Sampling noise can give a nonphysical estimate. No positivity fit is applied.
    """
    if len(scores) != 4 or any(len(row) != 3 for row in scores):
        raise ValueError("expected four settings with three mask scores each")
    result = {}
    for mask in range(1, 4):
        rhs = [4*F(row[mask-1])-2 for row in scores]
        coordinates = [sum(a*b for a, b in zip(col, rhs, strict=True))/2
                       for col in zip(*design(mask))]
        for j, edge in enumerate(pairs(mask)):
            result[edge] = tuple(coordinates[2*j:2*j+2])
    return result
