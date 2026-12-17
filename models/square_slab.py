"""Rational enclosure for distance from a fair shared layer sign."""
from fractions import Fraction as F


def floor_root(x, n, precision):
    """Largest k/precision with (k/precision)^n <= x for 0 <= x <= 1."""
    if not 0 <= x <= 1 or n < 1 or precision < 1:
        raise ValueError("invalid root parameters")
    lo, hi = 0, precision+1
    rhs = precision**n*x.numerator
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**n*x.denominator <= rhs:
            lo = mid
        else:
            hi = mid
    return F(lo, precision)


def distance(layers, reach, precision=10**15):
    """Enclose 1/2 - (1 - 2^(-reach/layers))^(layers/reach)."""
    if not 1 <= reach <= layers:
        raise ValueError("reach must lie between one and the layer count")
    epsilon = F(1,precision)
    a = floor_root(F(1,2**reach), layers, precision)
    lo = floor_root(max(0,1-a-epsilon)**layers, reach, precision)
    hi = floor_root((1-a)**layers, reach, precision)+epsilon
    return max(F(0),F(1,2)-hi), min(F(1,2),F(1,2)-lo)


if __name__ == "__main__":
    for reach in range(1,9):
        lo, hi = distance(8,reach)
        print(reach, float(lo), float(hi))
