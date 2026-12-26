"""Exact observable direction in a noisy parity encoding of a six-cycle."""
from fractions import Fraction as F
from math import prod
from itertools import product

SIGNS = (1,1,-1,1,-1,-1)


def moment(m, positions, flip=0):
    """Expected sign product at a set of distinct positions."""
    total = 0
    for i in range(m):
        blocks = {(t+i)//m for t in positions}
        if len(positions) == m*len(blocks):
            total += sum(prod(SIGNS[(j+k)%6] for k in blocks) for j in range(6))
    return F(total,6*m)*(1-2*F(flip))**len(positions)


def law(m, n, flip=0):
    """Direct word law by mixing all possible block and cycle origins."""
    rho = (1-2*F(flip))**m
    table = {}
    for word in product((1,-1),repeat=n):
        weight = 0
        for offset in range(m):
            blocks = tuple(prod(word[i:i+m]) for i in range(offset,n-m+1,m))
            weight += sum(prod(1+rho*z*SIGNS[(j+k)%6] for k,z in enumerate(blocks))
                          for j in range(6))
        table[word] = F(weight,6*m*2**n)
    return table


def first_tv(m,flip=0):
    return F(2,3*m)*abs(1-2*F(flip))**(3*m)


def split_rank(m,flip=0):
    rho = (1-2*F(flip))**m
    if not rho:
        return 1
    return 6*(2*m-1)
