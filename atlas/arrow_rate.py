"""Pairwise confusion and exponential playback rate for the six-cycle."""
from fractions import Fraction as F
from math import comb, log1p, expm1, log


def rates(m, p):
    """Aligned and displaced error exponents in nats per raw reading."""
    if m < 2 or not 0 <= p <= 1:
        raise ValueError("invalid experiment")
    if p in (0, 1):
        return float("inf"), -log1p(-.5)/m
    r2 = expm1(2*m*log1p(-2*min(p,1-p))) if p != .5 else -1.
    # r2 equals rho squared minus one. Use direct powers for weak signals.
    z = abs(1-2*p)**(2*m)
    aligned = -log1p(-z)/(6*m) if z < .5 else -log(-r2)/(6*m)
    displaced = -log1p(-z/(2*(1+(-r2)**.5)))/m
    return aligned, displaced


def aligned_overlap(misses,rho):
    u = (1+F(rho))/2
    v = 1-u
    return sum(comb(misses,k)*min(u**k*v**(misses-k), v**k*u**(misses-k))
               for k in range(misses+1))


def displaced_overlap(b,rho):
    u = (1+abs(F(rho)))/2
    # Count equal scores once, and twice the event that the biased score loses.
    return sum(comb(b,k)*u**k*(1-u)**(b-k)*
               (comb(b,k)+2*sum(comb(b,j) for j in range(k+1,b+1)))
               for k in range(b+1))/2**b
