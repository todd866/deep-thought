"""Exact moment-matched shared fault laws at the failure boundary."""
from fractions import Fraction as F
from math import comb


def edge_pair(d):
    """Return failing and successful laws as (weight, bias) pairs."""
    if not isinstance(d, int) or d < 1:
        raise ValueError("positive measurement order required")
    m = d + 1
    gap = F(1, 100 * 8**m)
    a = [(F(2, 3), F(0))]
    b = [(F(2, 3) - gap, F(0))]
    scale = gap * comb(2*m, m)
    for j in range(1, m+1):
        weight = scale * comb(m, j) * F(j, m+j)
        (b if j % 2 else a).append((weight, F(m+j, 20*m)))
    mass = 1 - sum(w for w, z in a)
    bias = (F(1, 50) - sum(w*z for w, z in a)) / mass
    return a + [(mass, bias)], b + [(mass, bias)]
