"""Exact observation budgets at the first potentially informative order."""
from fractions import Fraction as F
from math import comb, ceil
from atlas.fault_order import twins


def phase_moment(m, k, sign):
    """Uniform regular 2m-gon, restricted to even (+) or odd (-) vertices."""
    if m < 2 or k < 0 or sign not in (-1, 1):
        raise ValueError("invalid phase law")
    return F(comb(2*k, k) + 2*sum(sign**j * comb(2*k, k-j*m)
                                  for j in range(1, k//m+1)), 4**k)


def observation_laws(d):
    """Moments through the first detectable order, oriented for addition."""
    if d < 1:
        raise ValueError("positive order required")
    m = d+1
    a, b = twins(d)
    def moment(law, k):
        return sum(w*z**k for w, z in law)
    sign = 1 if moment(a, m) > moment(b, m) else -1
    def mix(law, s):
        return [F(19, 20)*moment(law, k) + F(1, 500)*phase_moment(m, k, s)
                + F(6, 125)*(k == 0) for k in range(m+1)]
    return mix(a, sign), mix(b, -sign)


def ticks(d):
    """Universal necessary and example sufficient counts for error <= 1/3."""
    if d < 1:
        raise ValueError("positive order required")
    return ceil(F(2*16**d, 27)), 12*500**2*16**d
