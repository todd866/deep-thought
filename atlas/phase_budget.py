"""Optimal cosine-parity response under a density and slope budget."""
from math import acos, cos, expm1, log1p, pi, prod
from atlas.parity_ledger import crossover

A = pi/2


def envelope(n, slope, budget=.9):
    if n < 1 or slope < 0 or not 0 <= budget < 1:
        raise ValueError("invalid dimension, slope or contrast")
    span = A*slope
    if span <= budget:
        return span/(n+1)
    return span/(n+1)*(-expm1((n+1)*log1p(-budget/span)))


def required(n, target=None, budget=.9):
    if target is None:
        target = 1-2*crossover()
    if not 0 < target < budget < 1:
        raise ValueError("target must lie strictly inside contrast budget")
    lo, hi = 0., 1.
    while envelope(n, hi, budget) < target:
        hi *= 2
    for _ in range(60):
        mid = (lo+hi)/2
        if envelope(n, mid, budget) < target:
            lo = mid
        else:
            hi = mid
    return (lo+hi)/2


def extremal(angles, slope, budget=.9):
    c = [cos(x) for x in angles]
    d = min(A-acos(abs(x)) for x in c)
    return 1+prod(1 if x >= 0 else -1 for x in c)*min(budget, slope*d)


def dirichlet_floor(n, correlation):
    return (n+1)*(n+2)*correlation**2/(2*A*A)
