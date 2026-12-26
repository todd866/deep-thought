"""Moments of a single pair for the full observation width tradeoff."""
from fractions import Fraction as F
from math import comb, exp, pi, asin, cos, log, lgamma
from atlas.fault_order import twins
from atlas.fault_time import phase_moment


def grid_moment(m, k, parity):
    return sum(comb(m, j)*F(j, m)**k
               for j in range(parity, m+1, 2))/2**(m-1)


def families(d, order):
    """Both grid orientations. At least one works across all widths."""
    if d < 1 or order < d+1:
        raise ValueError("include the first unmatched moment")
    m = d+1
    a, b = twins(d)
    def base(law, parity):
        return [F(19, 20)*sum(w*z**k for w, z in law)
                + F(3, 2000)*grid_moment(m, k, parity)
                + F(6, 125)*(k == 0) for k in range(order+1)]
    for parity in (0, 1):
        x, y = base(a, parity), base(b, 1-parity)
        sign = 1 if x[m] >= y[m] else -1
        def finish(v, s):
            return [u+phase_moment(m, k, s)/2000 for k, u in enumerate(v)]
        yield finish(x, sign), finish(y, -sign)


def score(signs, m):
    """Conditional average over Poisson prefix lengths for exchangeable signs."""
    h = len(signs)
    if m < 2 or h < 32*m or any(x not in (-1, 1) for x in signs):
        raise ValueError("need at least 32m signs")
    t = asin(2*pi*m/h)
    # Start at the mode to avoid a zero initial Poisson weight.
    mid = h//2
    weights = [0.]*(h+1)
    weights[mid] = exp(-h/2 + mid*log(h/2) - lgamma(mid+1))
    for j in range(mid, 0, -1):
        weights[j-1] = weights[j]*2*j/h
    for j in range(mid, h):
        weights[j+1] = weights[j]*h/(2*(j+1))
    total, result = 0, weights[0]
    for j, s in enumerate(signs, 1):
        total += s
        result += weights[j]*cos(t*total)
    return result
