"""All-history bounds in turns. A full phase circle has length one."""
from fractions import Fraction
from math import ceil, prod


def bounds(m, spans):
    """Return integer lower bound, grid sizes, and achieved peak width."""
    a = tuple(Fraction(str(x)) for x in spans)
    if type(m) is not int or m < 1 or not a or not all(0 < x < Fraction(1,2) for x in a):
        raise ValueError("positive rounds and arc spans strictly between zero and half a turn")
    ratios = tuple(m/x for x in a)
    grids = tuple(map(ceil, ratios))
    return ceil(prod(ratios)), grids, prod(grids)


def update(state, angles, grids):
    """Add nearest bin indices modulo the corresponding grid sizes."""
    return tuple((i + (Fraction(str(a))*w + Fraction(1,2))//1) % w
                 for i,a,w in zip(state, angles, grids, strict=True))
