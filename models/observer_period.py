"""Minimum shifted uniform grid at ideal readout for m >= 5."""
from fractions import Fraction
from functools import lru_cache


@lru_cache(None)
def period(n):
    if n < 1:
        raise ValueError("positive period required")
    v = (n & -n).bit_length()-1
    odd = n >> v
    if odd == 1:
        return v,0,0
    h,r = 1,2%odd
    while r not in (1,odd-1):
        h,r = h+1,(2*r)%odd
    return v,h,(1 if r==1 else -1)


def origin(n):
    """A fixed shift in turns for any non-dyadic period."""
    v,h,s = period(n)
    if not h:
        raise ValueError("non-dyadic clock required")
    quotient = (2**h-s)//(n>>v)
    factor = 3
    while quotient%3 == 0:
        factor *= 3
        quotient //= 3
    return Fraction(1,n*factor)


def minimum(m):
    if type(m) is not int or m < 5:
        raise ValueError("need integer m >= 5")
    for n in range(m, 5*(m+1)):
        v,h,_ = period(n)
        if h and v+2*h > m:
            return n
    raise ArithmeticError("power-of-three upper bound violated")


def returning_origin(n):
    """Exact fold after 2h and a uniform angle gap, for h >= 3."""
    v,h,s = period(n)
    if h < 3:
        raise ValueError("return construction needs h >= 3")
    b = 2**h+s
    beta = Fraction(round(Fraction(b,3)),b)
    q = (2**h-s)//(n>>v)
    k = round(Fraction(q,4)-beta)
    return (k+beta)/(q*n)
