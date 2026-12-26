"""Exact pair probabilities and conservative certificates for a resetting clock."""
from fractions import Fraction as F


def step(p, keep):
    return [keep*p[i-1]+(1-keep)/len(p) for i in range(len(p))]


def pair(m, keep, flip, lag):
    """Uniform start, probability of two observed ones separated by lag."""
    if lag < 1:
        raise ValueError("distinct readings required")
    keep, flip = F(keep), F(flip)
    sensor = [1-flip]+[flip]*(m-1)
    p = [x/m for x in sensor]
    for _ in range(lag):
        p = [keep*p[i-1]+(1-keep)*sum(p)/m for i in range(m)]
    return sum(x*y for x, y in zip(p, sensor))


def certificate(m, keep, flip):
    """Stationary score margin, discarded readings, trial length and pass gap."""
    keep, flip = F(keep), F(flip)
    if m < 2 or not 0 < keep < 1 or not 0 <= flip <= 1 or flip == F(1,2):
        raise ValueError("need a resetting clock and informative sensor")
    d = (1-2*flip)**2 * keep**(2*m-1) / m**2
    def enough(n):
        return 4*keep**n <= d
    lo, hi = 0, 1
    while not enough(hi):
        lo, hi = hi, 2*hi
    while hi-lo > 1:
        mid = (hi+lo)//2
        if enough(mid):
            hi = mid
        else:
            lo = mid
    return d, hi, hi+2*m, d/4
