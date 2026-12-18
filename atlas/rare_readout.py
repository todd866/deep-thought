"""Two deterministic branches chosen by the first input angle."""
from fractions import Fraction
from math import isqrt


def grid(m, error):
    r = 16*m/error
    return 1+isqrt((r.numerator-1)//r.denominator)


def schedule(m, delta, b):
    """Rows are (probability, first grid, second grid). Zero skips a stream."""
    delta, b = map(lambda x: Fraction(str(x)), (delta, b))
    if type(m) is not int or m < 1 or not 0 < max(delta,b) <= Fraction(1,4) or min(delta,b) <= 0:
        raise ValueError("need positive rounds and parameters in (0,1/4]")
    if m*(delta-b) >= 1:
        p = (delta+b)/2
        w = grid(m, (delta-b)/2)
        return ((p, 0, w), (1-p, w, 0))
    return ((2*b, grid(m, min(Fraction(1,2), delta/(4*b))), grid(m, Fraction(1,2))),
            (1-2*b, grid(m, delta/2), 0))


def certificate(m, rows):
    """Charge at most 16m/w² loss on a tracked channel, even after arc selection."""
    def retained(w):
        return 1-Fraction(16*m, w*w) if w else 0
    return tuple(sum(row[0]*retained(row[j]) for row in rows) for j in (1,2))


def width(rows):
    return sum((x or 1)*(y or 1) for _,x,y in rows)
