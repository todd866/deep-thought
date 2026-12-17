"""Fixed-reader robustness in the hidden-clock game. Angles are in radians."""
from fractions import Fraction as F
from math import cos, isqrt

from models.square_spectrum import certify, design


def tapered():
    pairs = []
    for i in range(1,52,2):
        x = i/52
        r = 1-.13*(1-.4*x**4)/64
        angle = 4.732*x*(1-.04*x**4)/64
        pairs.append((-r*r,2*r*cos(angle)/(1+r*r)))
    return pairs


def sqrt_lower(v):
    return F(isqrt(10**24*v.numerator//v.denominator),10**12)


def guarantee(n,m,nominal_squared,offset,jitter):
    """Certified normalized bias, allowing both errors at the same time."""
    nominal = sqrt_lower(nominal_squared)
    radius = sqrt_lower(2*(1-nominal))+F(1,10**12)
    speed = sqrt_lower(F(m))+F(1,10**12)
    distance = radius+(n+1)*speed*offset
    return 1-distance**2/2-(n+1)*m*jitter**2/2


def cases():
    for pairs,u,v in [(tapered(),50,20000),(design(4096,64,5.8,.16),500,50000)]:
        ratio = certify(4096,pairs)
        robust = guarantee(4096,2*len(pairs),ratio,F(u,10**9),F(v,10**9))
        yield len(pairs)+1, sqrt_lower(ratio), robust


if __name__ == "__main__":
    for bits,ideal,robust in cases():
        print(bits, int(10**6*ideal), int(10**6*robust), "millionths of optimal bias")


def depolarized_squared(n,d=10**6):
    """Exact optimal squared fraction with active depolarization 1/d, q=1/2."""
    from math import comb
    a,b = d*d,(d-1)**2
    term = total = a**n
    for k in range(n):
        term = term*b*(n-k)**2//(a*(k+1)**2)
        total += term
    return F(b*total,a**(n+1)*comb(2*n,n))
