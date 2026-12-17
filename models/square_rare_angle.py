"""Exact response envelope for Bob's tilted singleton and all-X column."""
from fractions import Fraction as F


def response(q, c):
    q, c = F(q), F(c)
    if not (0 <= q <= 1 and 0 <= c <= 1):
        raise ValueError("expected a first-quadrant half-angle and nonnegative correlation")
    a = 1/(1+q*q)
    def envelope(k):
        return max(F(1,2), k+max(a-k,0)**2/(2*a))
    return envelope(c*(1+q*a)) + envelope(c*(1-q*a))


def maximizing_interval(c, steps=64):
    c = F(c)
    if not F(49,50) <= c <= 1:
        raise ValueError("high-correlation formula only")
    lo, hi = F(0), F(1)
    for _ in range(steps):
        q = (lo+hi)/2
        if c - (1+c)*q - c*q**3 > 0:
            lo = q
        else:
            hi = q
    return lo, hi


def score_bounds(c):
    c = F(c)
    lo, hi = maximizing_interval(c)
    # 1-q+q² decreases up to 1/2, and the denominator increases.
    if hi > F(1,2):
        raise ArithmeticError("root interval too wide")
    upper = 2*c+(1-c*(1-hi+hi*hi))**2/(2*(1+lo*lo))
    return response(lo,c), upper


def probability(chsh):
    return (14+chsh)/18


if __name__ == '__main__':
    for c in (F(986171291379,10**12), F(986171291380,10**12), F(1)):
        lo, hi = score_bounds(c)
        print(c, 'q', float(maximizing_interval(c)[0]), 'score', float(probability(lo)),
              'above' if lo > 2 else 'below' if hi < 2 else 'undecided')
