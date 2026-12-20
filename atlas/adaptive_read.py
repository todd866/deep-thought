"""Exact rational decoder. The caller supplies one gain-comparator callback."""
from fractions import Fraction as F


def gain(n):
    return F(2**n, 99 + 2**n)


EDGES = tuple((gain(i) + gain(j)) / 2 for i, j in
              ((11, 12), (12, 13), (13, 14), (14, 15), (15, 18)))


def lower(i, rank):
    """Lower envelope for 27 times the register half-difference."""
    return sum(2 * 3**j * gain(8+i+j) * ((rank >> j) & 1)
               for j in range(3)) - F(405, 1000)


LOW = tuple(tuple(lower(i, k) for k in range(8)) for i in range(6))


def recover(x, y, gain_below):
    """Return oldest through newest. Valid from write 11 under model assumptions."""
    z = 27 * (F(x) - F(y)) / 2
    candidate = max((k for k in range(8) if LOW[0][k] <= z), default=0)
    first_fail = next((i for i in range(6) if LOW[i][candidate] > z), 6)
    keep = first_fail == 6 or (first_fail > 0 and gain_below(EDGES[first_fail-1]))
    rank = candidate if keep else max(0, candidate-1)
    return tuple((rank >> j) & 1 for j in range(3))
