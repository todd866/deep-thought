"""Exact areas for three one-bit observations on a torus shift.

x and y are independent turns. Sensors read x, harmonic*y and 2*y-x
through a half-circle centered on zero. Boundaries have zero area.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product


def clip(poly, a, b, c):
    """Intersect a convex polygon with a*x+b*y <= c."""
    out = []
    for p, q in zip(poly, poly[1:]+poly[:1]):
        u = a*p[0]+b*p[1]-c
        v = a*q[0]+b*q[1]-c
        if u <= 0:
            out.append(p)
        if (u <= 0) != (v <= 0):
            out.append(tuple(s+(t-s)*u/(u-v) for s, t in zip(p, q)))
    return out


def area(poly):
    return abs(sum((x*v-y*u for (x,y), (u,v) in zip(poly, poly[1:]+poly[:1])), F(0)))/2


def bits(harmonic):
    if type(harmonic) is not int or harmonic < 1:
        raise ValueError("require a positive integer harmonic")
    square = [(F(x), F(y)) for x, y in [(0, 0), (1, 0), (1, 1), (0, 1)]]
    cells = [((), square)]
    for a, b in [(1, 0), (0, harmonic), (-1, 2)]:
        new = []
        for key, poly in cells:
            for i in range(2*min(0, a), 2*(max(0, a)+b)+1):
                part = clip(clip(poly, a, b, F(2*i+1, 4)), -a, -b, F(1-2*i, 4))
                if area(part):
                    new.append((key+((-1)**(i%2),), part))
        cells = new
    hist = Counter()
    for key, poly in cells:
        hist[key] += area(poly)
    return hist


def accuracy(hist):
    """Equal direction priors. Reverse law is independent for width >= 3."""
    return sum(max(hist[key], F(1, 8)) for key in product((-1, 1), repeat=3))/2


if __name__ == "__main__":
    for h in range(1, 7):
        law = bits(h)
        print(h, sum(a*b*c*p for (a,b,c), p in law.items()), accuracy(law))
