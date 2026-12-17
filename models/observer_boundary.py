"""Finite comparison protocols for bounded adversarial threshold errors."""
from fractions import Fraction as F
from math import ceil


def depth(radius, goal, drift):
    radius, goal, drift = map(F, (radius, goal, drift))
    if not 0 <= drift < goal <= radius:
        raise ValueError("require 0 <= drift < goal <= radius")
    return (ceil((radius-drift)/(goal-drift))-1).bit_length()


def locate(ask, center, radius, goal, drift):
    """Bisect the excess radius above the unavoidable uncertainty."""
    center = F(center)
    width = F(radius)-F(drift)
    for _ in range(depth(radius, goal, drift)):
        width /= 2
        center += width if ask(center) else -width
    return center


def grid_plan(epsilon, drift):
    """Return phase count and comparisons per phase for the full cube."""
    epsilon, drift = F(epsilon), F(drift)
    if not 0 <= drift < epsilon < 1:
        raise ValueError("require 0 <= drift < epsilon < 1")
    return ceil(F(128,3)/(epsilon-drift)), depth(F(10,3), (epsilon+drift)/2, drift)


def grid(ask, epsilon, drift):
    """ask takes phase in turns and nominal threshold. Decode by nearest phase."""
    n, _ = grid_plan(epsilon, drift)
    return tuple(locate(lambda h: ask(F(i,n), h), 0, F(10,3),
                        (F(epsilon)+F(drift))/2, drift) for i in range(n))
