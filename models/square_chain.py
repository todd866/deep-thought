"""Exact finite windows and the central projection of an infinite chain."""
from fractions import Fraction as F
from math import isqrt


def r(j):
    return 1+F(1,j+4)


def window(k):
    if type(k) is not int or k < 1:
        raise ValueError("positive integer window index required")
    rows = []
    for i in range(-2*k, 2*k):
        p = F(3,8) if i%2 else F(3,16)
        rows.append((str(i),str(i+1),p,p))
    for j in range(1,k+1):
        for i,p in ((-2*j,F(3,8)/r(j)**2), (2*j,F(3,16)*r(j)**2)):
            rows.append((str(i),str(i),p,p))
    return rows


def cutoff(k):
    """Return degree and ratio for the finite optimum."""
    if type(k) is not int or k < 1:
        raise ValueError("positive integer window index required")
    n = 4*k+1
    return n, 2**n/r(k)**4


def center(error, k=None):
    """Return a controlling pin index and exact bounds on m_0 squared.

    k=None uses the full infinite chain. None as the pin means a limit.
    """
    e = F(error)
    if not F(1,3) <= e <= F(3,8):
        raise ValueError("tested range is [1/3,3/8]")
    if k is not None and (type(k) is not int or k < 1):
        raise ValueError("positive integer window index required")
    scale = F(3,8)*(1-e)
    a = (1+e)/(2*(1-e))
    if a == 1:
        j = k
        b = 1 if j is None else r(j)
    else:
        target = a/(a-1)
        root = isqrt((target.numerator-1)//target.denominator)+1
        j = max(1,root-5)
        if k is not None:
            j = min(j,k)
        b = a**j*r(j)
    return j, scale/b**2, scale*a*b**2
