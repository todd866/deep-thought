"""Nonadaptive sparse observations for the known dyadic target."""
from math import isqrt


def schedule(states):
    if states < 3:
        raise ValueError("at least three states required")
    probes = set()
    q = 1
    while 3*q <= states:
        n = states//q
        k = max(1,isqrt(n//6))
        probes.update(q*(2+12*i) for i in range(k))
        for c in (5,11):
            probes.update(q*y for y in range(c,n+12*k-9,12*k))
        q *= 2
    return sorted(probes)


def witness(states,p):
    if not (3 <= p <= states and p%3 == 0):
        raise ValueError("ineligible period")
    q = p & -p
    k = max(1,isqrt((states//q)//6))
    t = (p//q)//12
    i = (-t)%k
    x = q*(2+12*i)
    return x,x+p


def lower_bound(states):
    """Rate-constrained cycles, deadline floor(5S/3), exact decisions."""
    if states < 3:
        raise ValueError("at least three states required")
    # Number of eligible p strictly above 5S/9.
    num = states//3-(5*states)//27
    return min((states+5)//6,isqrt(4*num-1)+1)
