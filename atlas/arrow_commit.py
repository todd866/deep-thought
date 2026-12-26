"""Rational memory guarantees for autonomous playback decisions."""
from fractions import Fraction as F
from itertools import product
from math import prod


def bounds(m, flip, target):
    """Necessary live states, sufficient live states, walk half-width, error."""
    p, goal = F(flip), F(target)
    if m < 2 or not 0 < p < 1 or p == F(1,2) or not 0 < goal < F(1,2):
        raise ValueError("need informative full support and a sub-chance error target")
    r = abs(1-2*p)**m
    need = 1/goal-1
    def first(base):
        # Integer comparisons avoid rounding near exact powers.
        def reaches(n):
            return (base.numerator**n)*need.denominator >= (base.denominator**n)*need.numerator
        lo,hi = 0,1
        while not reaches(hi):
            lo,hi = hi,2*hi
        while hi-lo>1:
            mid = (hi+lo)//2
            if reaches(mid):
                hi = mid
            else:
                lo = mid
        return hi
    necessary = first(((1+r)/(1-r))**2)
    mu = 2*r**3/(3*m)
    odds = (1+mu)/(1-mu)
    h = first(odds)
    return necessary, (15*m-1)*(2*h-1), h, 1/(1+odds**h)


def forests(rows, start=0):
    """Outgoing edge assignments, live nodes followed by two absorbing labels."""
    n = len(rows)
    mass = [F(0),F(0)]
    for out in product(range(n+2),repeat=n):
        ends = []
        for i in range(n):
            j = i
            for _ in range(n):
                if j >= n:
                    break
                j = out[j]
            if j < n:
                break
            ends.append(j-n)
        else:
            mass[ends[start]] += prod(rows[i][j] for i,j in enumerate(out))
    return tuple(mass)
