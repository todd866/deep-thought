"""Bounds for reading a periodic codimension-one sign with refreshed or held masks."""
from fractions import Fraction as F
from math import ceil, isqrt

from models.square_flux import P, Z
from models.square_frame import components, OUTCOMES


def affinity_upper():
    total = 0
    for o in OUTCOMES:
        a,b = components(o,1)
        v = (a*a-b*b)*10**20
        total += isqrt(v.numerator//v.denominator)+1
    return F(total, 10**10)


def necessary(d, side, repeats):
    if d < 2 or side < 3 or not 1 <= repeats <= 4:
        raise ValueError("requires dimension >= 2, side >= 3 and 1 to 4 repeats")
    p = 1-(1-P)**repeats
    z = {1: Z, 2: F(4), 3: F(5,2), 4: F(17,10)}[repeats]
    assert p*z < 1 and p*(z+1/z+2) <= 1+3*p*p
    sheet = side*p/z**(side-1)
    return ceil(1/(4*sheet**(side**(d-2))))


def error_bound(d, side, repeats):
    if d < 2 or side < 3 or repeats < 1:
        raise ValueError("invalid grid or repeat count")
    factor = (2*d-1)*F(958,1000)**repeats
    if factor >= 1:
        return F(1)
    # Start on one of the positive seam bonds of a winding cycle.
    return min(F(1), side**(d-1)*factor**side/((2*d-1)*(1-factor)))


if __name__ == "__main__":
    print("affinity upper", affinity_upper())
    for d,side in ((2,8),(3,6),(3,8),(3,12),(4,6)):
        print(d,side,necessary(d,side,1),necessary(d,side,4),
              float(error_bound(d,side,64)))
