"""Exact finite-horizon error for stable levels 1, 2, 3 with fresh uniform noise."""
from fractions import Fraction
from math import comb


def error(n, threes=None, weights=(1, 1, 1)):
    """None switches to radius 2 on first silence. An integer fixes the count of 3s."""
    if n < 0 or (threes is not None and not 0 <= threes <= n):
        raise ValueError("invalid probe count")
    a, b, c = weights
    if min(weights) < 0 or not sum(weights):
        raise ValueError("invalid prior")
    k = n if threes is None else threes
    # All firings, scaled by 12**n.
    mass = (a*8**k*9**(n-k), b*10**k*12**(n-k), c*12**n)
    loss = sum(mass)-max(mass)
    if threes is None:
        # First silence at step i+1. Any further silence identifies level 1.
        loss += sum(min(a*8**i*4*9**(n-i-1), b*10**i*2*12**(n-i-1))
                    for i in range(n))
    else:
        # No silence at 2 and j silences at 3.
        loss += sum(comb(k,j)*min(a*8**(k-j)*4**j*9**(n-k),
                                  b*10**(k-j)*2**j*12**(n-k))
                    for j in range(1,k+1))
    return Fraction(loss, sum(weights)*12**n)


def fixed(n, weights=(1, 1, 1)):
    return min((error(n,k,weights), k) for k in range(n+1))


def counter_error(n, weights=(1, 1, 1)):
    """Guess 3, 2, 1 for zero, one, or multiple silences respectively."""
    a, b, c = weights
    if n < 0 or min(weights) < 0 or not sum(weights):
        raise ValueError("invalid horizon or weights")
    return (b*Fraction(5,6)**n + a*(4*Fraction(3,4)**n - 3*Fraction(2,3)**n))/sum(weights)
