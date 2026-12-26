"""Approximate a uniform shared phase in total variation, at one cut."""
from fractions import Fraction as F
from math import isqrt, sqrt


def feasible(m, r, error):
    if m < 1 or r < 1 or not isinstance(error, (int, F)) or not 0 <= error <= 1:
        raise ValueError("positive sizes and a rational error in [0,1] required")
    target = m*(1-error)
    full = int(target)
    frac = target-full
    k, b = divmod(full, r)
    slack = m-r*k*k-b*(2*k+1)-frac
    return slack >= 0 and slack**2 >= 4*k*k*frac


def minimum(m, error):
    lo, hi = 1, m
    if not feasible(m, hi, error):
        raise ValueError("invalid budget")
    while lo < hi:
        mid = (lo+hi)//2
        if feasible(m, mid, error):
            hi = mid
        else:
            lo = mid+1
    return lo


def plan(m, r):
    """For each state return (full labels, spare mass in units of 1/m)."""
    if not 1 <= r <= m:
        raise ValueError("require 1 <= states <= phases")
    k = isqrt(m//r)
    b, e = divmod(m-r*k*k, 2*k+1)
    return [(k+1, 0)]*b+[(k,e)]+[(k,0)]*(r-b-1)


def overlap(m, r):
    return sum(k+(sqrt(k*k+e)-k)**2 for k,e in plan(m,r))/m


if __name__ == '__main__':
    for m in (5, 24, 1024):
        print(m, [minimum(m, F(i,100)) for i in (0,1,10,25,50,90)])
