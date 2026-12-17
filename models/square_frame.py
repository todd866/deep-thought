"""Exact information bounds for a parity constraint on the hidden signs."""
from fractions import Fraction as F
from itertools import product
from math import ceil

OUTCOMES = tuple(product((-1, 1), repeat=4))


def components(outcome, rho):
    x, y, a, b = outcome
    return (F((5+y)*(5+b)+x*a, 400),
            F(2*x*(5+b)+2*a*(5+y)+rho*(x*b-y*a), 800))


def inner(rho, sigma):
    return sum(components(o,rho)[1]*components(o,sigma)[1]/components(o,rho)[0]
               for o in OUTCOMES)


def limits(k):
    """Necessary and sufficient block counts for equal-prior binary success >= 75%."""
    if k < 1:
        raise ValueError("positive parity length required")
    ratio = max(abs(b/a) for o in OUTCOMES for r in (0, 1)
                for a,b in [components(o,r)])
    delta = inner(1,1)**k - inner(0,0)**k
    return ceil((1-ratio**k)/delta), ceil(16*(1+ratio**k)/delta)


if __name__ == "__main__":
    for size in (1, 2, 4, 8, 12):
        print(size, *limits(size))
