"""Rational paths to permanent failure and a revisable majority test."""
from fractions import Fraction as F
from math import prod


def path(d, r):
    """r=0 gives the limit law. Positive r gives successful alternatives."""
    if d < 1 or r < 0:
        raise ValueError("positive order and nonnegative index required")
    nodes = [F(1, 10)+F(i, 5*d) for i in range(d+1)]
    e = F(1, 1000*d*(d+1)*12**d*r) if r else F(0)
    law = [(F(9, 10), e)]
    for x in nodes:
        def basis(t):
            return prod((t-y)/(x-y) for y in nodes if y != x)
        w = F(1, 10*(d+1))+F(9, 10)*(basis(0)-basis(e))
        law.append((w, x))
    return law


def schedule(j, risk=F(1, 3)):
    """Return panel count and strict score threshold for width j."""
    if j < 1 or not 0 < risk < F(1, 2):
        raise ValueError("positive stage and risk in (0,1/2) required")
    from math import ceil
    return ceil(2*j**4/F(risk)), F(1, 3)+F(1, j)


def vote(j, score_sum, risk=F(1, 3)):
    """Input the sum of panel majority signs, ties counting zero."""
    count, threshold = schedule(j, risk)
    if abs(score_sum) > count:
        raise ValueError("score exceeds panel count")
    return score_sum > threshold*count
