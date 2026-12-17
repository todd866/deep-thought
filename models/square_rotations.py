"""Exact lag certificates for the countable switching model."""
from fractions import Fraction as F
from math import isqrt

if __package__:
    from .square_rates import block
else:
    from square_rates import block


def two_hits(a, b, shift):
    """Conditional on the mode, averaging the two starting signs."""
    if min(a, b) < 0 or a+b > F(1, 2):
        raise ValueError("require nonnegative adjacent lengths totalling at most half")
    s = F(shift) % 1
    t = min(s, 1-s)
    return max(F(0), min(t, a, b, a+b-t))/2


def extends(row, t):
    """Is the larger subinterval longer than t? Avoid evaluating its radical."""
    q, _, z = row
    return 2*t < q or t*(q-t) > z


def gap_bound(d, low, high):
    """Positive lower bound if the lag interval isolates the largest endpoint."""
    rows = [block(d, swap, True) for swap in (False, True)]
    if not 0 < low <= high < F(1, 2):
        return F(0)
    top = min((rows[0][-1], rows[1][-1]), key=lambda row: row[2])
    q, w, z = top
    others = [row for group in rows for row in group if row != top]
    if low <= q/2 or low <= block(d+1, False, True)[-1][0]:
        return F(0)
    if any(extends(row, low) for row in others) or not extends(top, high):
        return F(0)
    # (a-t)(t-b)=t(q-t)-z, and t-b <= q.
    return w*(high*(q-high)-z)/(2*q)


def lag_interval(k, bits=64):
    """Enclose k(sqrt(2)-1) modulo one by dyadic rationals."""
    if not isinstance(k, int) or k < 1:
        raise ValueError("positive integer lag required")
    scale = 1 << bits
    n = isqrt(2*k*k*scale*scale) % scale
    return F(n, scale), F(n+1, scale)


def witness(d, limit):
    for k in range(1, limit+1):
        lo, hi = lag_interval(k)
        bound = gap_bound(d, lo, hi)
        if bound:
            return k, bound
    return None
