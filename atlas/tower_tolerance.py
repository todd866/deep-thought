"""Exact state lower bound at rational joint total variation tolerance."""
from fractions import Fraction as F
from atlas.tower_memory import splice


def required(k, error):
    if not isinstance(error, (int, F)) or not 0 <= error < 1:
        raise ValueError("give a rational tolerance in [0,1)")
    n = (1-error)**3 / splice(k)
    return (n.numerator+n.denominator-1)//n.denominator


if __name__ == '__main__':
    for k in (8,10,12):
        print(2**k, *(required(k, e) for e in (0, F(1,10), F(1,2), F(9,10))))
