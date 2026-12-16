"""Exact mean loss when m independent circular distances are summed."""
from fractions import Fraction as F
from math import comb, factorial

if __package__:
    from .square_sweep import rate
else:
    from square_sweep import rate


def mean_loss(L, m, stage):
    if not isinstance(m, int) or m < 1:
        raise ValueError("need a positive number of spectator phases")
    a = rate(L)
    s = F(stage)
    mid = s - 1/(2*a)
    total = F(0)
    for lo, hi, slope in ((s-1/a, mid, a), (mid, s, -a)):
        for j in range(m+1):
            h = F(j, 2)
            if h >= hi:
                break
            c = F(1, 2) + slope*(h-mid)

            def primitive(u):
                return ((6*c-2*c*c)*u**m/m
                        + (6-4*c)*slope*u**(m+1)/(m+1)
                        - 2*slope**2*u**(m+2)/(m+2))

            total += (-1)**j * comb(m, j) * (
                primitive(hi-h) - primitive(max(F(0), lo-h)))
    return total * 2**m / (9*a*factorial(m-1))


def peak(L, m):
    return mean_loss(L, m, F(m, 4) + 1/(2*rate(L)))
