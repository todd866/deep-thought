"""Rational witnesses for a prescribed shared-fault contrast margin."""
from fractions import Fraction as F
from math import prod


def witness(d, r):
    if not 1 <= r <= d:
        raise ValueError("require 1 <= r <= d")
    gap = F(1, 100 * 512**r)
    a = [(F(2, 3), F(0))]
    b = [(F(2, 3)-gap, F(0))]
    w = gap * prod(F(i*i+r*r, i*i) for i in range(1, d+1))
    ratio = F(1)
    for j in range(d+1):
        if j:
            ratio *= F(d-j+1, d+j)
        mass = w if not j else 2*w*ratio*F(r*r, r*r+j*j)
        (a if j % 2 else b).append((mass, F(r*r+j*j, 20*d*d)))
    h = 1-sum(w for w, z in a)
    z = (F(1, 50)-sum(w*z for w, z in a))/h
    return a+[(h, z)], b+[(h, z)]


def certificate(d, k):
    if d < 1 or k < 17:
        raise ValueError("require positive order and at least 17 margin bits")
    r = min(d, k//17)
    n = (16000*d**4 + r**3 - 1)//r**3
    return n, witness(d, r)
