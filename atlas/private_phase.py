"""Probability laws for private-coin phase registers. Angles in radians."""
from cmath import exp
from math import floor, pi, sin


def chord(angle, w):
    if w < 3:
        raise ValueError("at least three bins")
    step = 2*pi/w
    j = floor(angle/step)
    # A quotient rounded onto a grid boundary can leave a negative residual.
    a = min(step, max(0., angle-j*step))
    p = sin(a)/(sin(a)+sin(step-a))
    return ((j % w, 1-p), ((j+1) % w, p))


def vertices(d):
    if d < 1:
        raise ValueError("positive channel count required")
    return [(-1-1j,)*d] + [tuple((1j)**(i%2) if j == i//2 else 0j
                                for j in range(d)) for i in range(2*d)]


def transition(vertex, j, angle):
    """One categorical draw replaces the current vertex index."""
    v = list(vertex)
    v[j] *= exp(1j*angle)
    n = 2*len(v)
    x = [a/(4*(n+1)) for z in v for a in (z.real,z.imag)]
    p = (1-sum(x))/(n+1)
    return [p]+[p+a for a in x]
