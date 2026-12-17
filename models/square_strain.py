"""Transverse dot changes for one selected pair in a low-coherence code."""
from math import sqrt, isqrt
from models.square_packing import excess


def graph(label,q,degree):
    """Polynomial graph code over a prime field, as q sparse positions."""
    if q<2 or any(q%d==0 for d in range(2,isqrt(q)+1)):
        raise ValueError("prime required")
    if not 0<=degree<q or not 0<=label<q**(degree+1):
        raise ValueError("invalid degree or label")
    coeff = []
    for _ in range(degree+1):
        label,c = divmod(label,q)
        coeff.append(c)
    def value(x):
        v = 0
        for c in reversed(coeff):
            v = (v*x+c)%q
        return v
    return frozenset(x*q+value(x) for x in range(q))


def target(z):
    return z-.5 if z>=0 else z+.5


def coordinates(z,a,b):
    """Old and new coordinates in the selected plane and residual lengths."""
    def one(t):
        y = (b-a*t)/sqrt(1-t*t)
        return a,y,sqrt(1-a*a-y*y)
    return one(z),one(target(z))


def changed(z,a,b,c,d,e):
    """Inputs ij,ik,jk,il,jl,kl. Return new kl for four distinct labels."""
    if max(map(abs,(z,a,b,c,d,e)))>1/32:
        raise ValueError("coherence exceeds certificate")
    (_,y,r),(_,v,s) = coordinates(z,a,b)
    (_,w,t),(_,u,h) = coordinates(z,c,d)
    return a*c+v*u+(e-a*c-y*w)*(s*h)/(r*t)


def gaps(z,a,b,c,d,e,rho):
    return (abs(excess(z,rho)-excess(target(z),rho)),
            abs(excess(e,rho)-excess(changed(z,a,b,c,d,e),rho)))
