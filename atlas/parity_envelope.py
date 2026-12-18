"""Lower envelope for independent noisy parity blocks with arbitrary memory."""
from fractions import Fraction
from math import log2
from atlas.parity_ledger import binary


def excess(e, r):
    """Normalised block loss above h(1/4) for an incoming Bernoulli(r) bit."""
    a = (1-e*r)/(2-r)
    return (.75*binary((1+r)/3) + .25*((2-r)*binary(a)+(1+r)*binary(e))
            - .75*binary((2-e)/3) - .25*binary(r))


def slope4(e, r):
    return (log2(r/(1-r*r)) + e*log2(1-e*r)
            + (1-e)*log2(1-r+e*r) + binary(e))


def exact_sign(e, r):
    """Compare 2^(denominator(e) * 4 * derivative) to one, exactly."""
    if not (isinstance(e, Fraction) and isinstance(r, Fraction)
            and 0 < e < 1 and 0 < r < 1):
        raise ValueError("interior rational arguments required")
    n, d = e.numerator, e.denominator
    power = ((r/(1-r*r))**d * ((1-e*r)/e)**n
             * ((1-r+e*r)/(1-e))**(d-n))
    return (power > 1) - (power < 1)


def zero(f, lo, hi):
    if not f(lo) < 0 < f(hi):
        raise ValueError("unbracketed root")
    for _ in range(55):
        mid = (lo+hi)/2
        if f(mid) < 0:
            lo = mid
        else:
            hi = mid
    return (lo+hi)/2


def matching_noise():
    return zero(lambda e: slope4(e, .75), .13, .14)
