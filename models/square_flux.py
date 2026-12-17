"""Rational bounds for a hidden horizontal sign on a square lattice torus."""
from fractions import Fraction as F
from math import ceil

from models.square_frame import inner

P = inner(1, 1)
Z = F(21, 2)
STEPS = ((1, 0), (-1, 0), (0, 1), (0, -1))


def weight(step):
    return 1 - P*Z**(-step[0])


def children(step):
    return sum(P*Z**d[0]*weight(d) for d in STEPS
               if d != (-step[0], -step[1]))


def blocks(width, height):
    if min(width, height) < 3:
        raise ValueError("simple periodic grid required")
    return (ceil(Z**(width-1)/(4*height*P)),
            ceil(4/(height*P**width)))


if __name__ == "__main__":
    for length in (3, 4, 8, 12, 16):
        print(length, *blocks(length, length))
