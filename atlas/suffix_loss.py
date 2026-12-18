"""Contrast fractions under private draws. Angles are radians."""
from cmath import exp
from math import cos, pi, sin
from atlas.private_phase import chord
from atlas.quarter_gate import scalar_cap


def limits(d, m):
    """Block construction, general minimum-width ceiling."""
    if not all(type(i) is int and i > 0 for i in (d,m)):
        raise ValueError("positive integral dimensions and rounds required")
    x = pi/(2*d+1)
    if d == 1:
        return (2**(-m),)*2
    return (2*d)**(-m), (sin(x)/x)**(m-1)/(2*d)


def scalar_limits(d, m):
    """Direct tree reader and best of the suffix and volume caps."""
    _, high = limits(d,m)
    leaves = 3
    while leaves < 2*d+1:
        leaves *= 3
    return (leaves-1)**(-m), min(high,scalar_cap(d,m))


def cyclic(w, m):
    if type(w) is not int or w < 3 or type(m) is not int or m < 1:
        raise ValueError("need at least three states and a positive horizon")
    return cos(pi/w)**m


def score(w, angles, kernel=chord):
    """Propagate the register law without using the product formula."""
    p = [1.]+[0.]*(w-1)
    for a in angles:
        q = [0.]*w
        for shift,weight in kernel(a,w):
            for i,t in enumerate(p):
                q[(i+shift)%w] += t*weight
        p = q
    return sum(t*cos(2*pi*i/w-sum(angles)) for i,t in enumerate(p))


def mean_support(points, samples):
    """Midpoint quadrature of the mean support function."""
    return sum(max((z*exp(-2j*pi*(k+.5)/samples)).real for z in points)
               for k in range(samples))/samples
