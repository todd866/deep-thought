"""Normalized horizontal path attaining the Hopf phase bound.

Time parameter q is arclength divided by π. The returned velocity is
with respect to physical arclength. The reference state is (1,0).
"""
from cmath import exp
from math import cos, sin, pi, sqrt


def radius(x, error):
    if x < 0 or not 0 <= error <= 2:
        raise ValueError("invalid normalized length or chord error")
    b = error / 2
    if x*b >= 1:
        return 1.
    a = sqrt(1-b*b)
    if x <= b:
        return x*x/(1+sqrt(1-x*x))
    return b*b/(1+a) + (x-b)*b/a


def witness(x, error, q):
    """Stop at the antipode if there is surplus budget."""
    radius(x, error)
    if not 0 <= q <= x:
        raise ValueError("time outside path")
    b = min(x, error/2)
    if not b:
        return (1, 0), (0, 0)
    a = sqrt(1-b*b)
    end = min(x, 1/b)
    extra = end-b
    if q > end:
        return (-1, 0), (0, 0)

    def free(t):
        c, s = cos(t), sin(t)
        e = exp(-1j*a*t)
        return (e*(c+1j*a*s), e*b*s), (e*(-b*s), e*(c-1j*a*s))

    if q <= b/2:
        return free(pi*q/b)
    if not extra:
        return free(pi*q/b)
    dt = pi*min(extra, q-b/2)
    rotations = exp(1j*dt*b/a), exp(-1j*dt*a/b)
    if q < b/2+extra:
        (z, w), _ = free(pi/2)
        z, w = z*rotations[0], w*rotations[1]
        return (z, w), (1j*b/a*z, -1j*a/b*w)
    point, velocity = free(pi*(q-extra)/b)
    return tuple(tuple(r*v for r,v in zip(rotations, pair)) for pair in (point, velocity))
