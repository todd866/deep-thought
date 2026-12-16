"""Uniform magic square with a one-way clue. Exact conditional answer laws."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import log2

INDICES = range(3)


def channel(score, labels=3):
    """P(clue=m | row=i), with a fixed shared choice of label names."""
    q = 3*(1-F(score))
    if not 0 <= q <= F(1,3) or labels not in (2,3):
        raise ValueError("require score in [8/9,1] and two or three labels")
    if labels == 3:
        return tuple(tuple(q if i == m else (1-q)/2 for m in INDICES)
                     for i in INDICES)
    a = 3*q/2
    return ((a,1-a),(1-a,a),(F(1,2),F(1,2)))


def information(rows):
    """Bits about the row, conditioned on shared randomness."""
    return sum(p/3*log2(3*p/sum(col)) for col in zip(*rows, strict=True)
               for p in col if p)


def mask(a,b,c,d):
    return ((a,b,a*b),(c,d,c*d),(a*c,b*d,a*b*c*d))


MASKS = tuple(mask(*s) for s in product((-1,1),repeat=4))


def transcript(score, i, j, labels=3, *, replace=False):
    """Average over shared cyclic row shifts, loss columns and even masks."""
    rows = channel(score,labels)
    law = Counter()
    for shift,k,g in product(INDICES,INDICES,MASKS):
        # Alice flips two signs on the reference row. Bob always flips
        # one sign per column, using the clue only on the special column.
        a = tuple(-s if i == shift and t != k else s for t,s in enumerate(g[i]))
        for m,p in enumerate(rows[(i-shift)%3]):
            if replace:
                p = F(1,labels)
            target = (m+shift)%3 if j == k else shift
            b = tuple(-g[t][j] if t == target else g[t][j] for t in INDICES)
            law[m,a,b] += p/(9*len(MASKS))
    return law


def joint(score, i, j, labels=3):
    law = Counter()
    for (_,a,b),p in transcript(score,i,j,labels).items():
        law[a,b] += p
    return law
