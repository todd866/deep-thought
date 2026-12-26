"""Exact finite-order twins for the balanced history sampler."""
from fractions import Fraction as F
from math import prod,ceil


def twins(d):
    if d<1:
        raise ValueError("order must be positive")
    nodes = [F(0),F(1,201*d*d)]+[F(j*j,d*d) for j in range(1,d+1)]
    raw = [1/prod(z-y for y in nodes if y!=z) for z in nodes]
    norm = sum(raw[::2])
    left = [(w/norm,z) for w,z in zip(raw[::2],nodes[::2])]
    right = [(-w/norm,z) for w,z in zip(raw[1::2],nodes[1::2])]
    anchor = F(1,5)-9*sum(w*z for w,z in left)
    def mix(law):
        return [(w*F(9,10),z) for w,z in law]+[(F(1,10),anchor)]
    return mix(left),mix(right)


def pattern(law,n,h):
    """Probability of one specified pattern with h flips among n coordinates."""
    return sum(w*((1-z)/2)**h*((1+z)/2)**(n-h) for w,z in law)


def peak(d,z):
    if z==0:
        return F(1)
    x = 1-2*z
    p,q = F(1),x
    for _ in range(d):
        p,q = q,2*x*q-p
    return (1-q)/(2*(d+1)**2*z)


def bounds(d):
    return ceil(F(4,225)*(d+1)**4),3*201**2*d**4


if __name__ == "__main__":
    for d in (1,2,5,10,20,100):
        a,b = twins(d)
        print(d,float(a[0][0]),*bounds(d))
