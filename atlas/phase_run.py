"""Exact overlap of a stationary finite generator with a running phase clock."""
from fractions import Fraction as F


def overlap(m, r, turns=1):
    if min(m, r, turns) < 1:
        raise ValueError("positive phases, states and turns required")
    k, b = divmod(m, min(m, r))
    return F(1, (k**(k*(min(m,r)-b)) * (k+1)**((k+1)*b))**turns)


def generator(m, r):
    """Initial distribution and (label, destination, probability) by state."""
    if not 1 <= r <= m:
        raise ValueError("require 1 <= states <= phases")
    groups = [range(i, m, r) for i in range(r)]
    return ([F(len(g), m) for g in groups],
            [[(j, ((j+1) % m) % r, F(1, len(g))) for j in g] for g in groups])
