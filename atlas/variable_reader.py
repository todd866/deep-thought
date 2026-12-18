"""Finite communication bounds for the smooth two-harmonic example."""
from math import exp, log2, pi
from atlas.joint_reader import bins_contrast, joint_contrast


def lower(n, target, scale):
    """Transcript entropy bound with volume cutoff (scale/n)^(n/2)."""
    a = joint_contrast()
    if not (0 < scale < n and 0 < target < a):
        raise ValueError("need interior scale and target")
    err = (1.125 + 5.4/pi - a)*exp(-pi*pi*scale/6)
    if err >= target:
        return 0.
    return n/2*log2(n/scale)*(target-err)/(a-err)


def upper(n, target, k):
    """One activation bit then k bits per coordinate on selected inputs."""
    if k < 2 or not 0 < target < joint_contrast():
        raise ValueError("need at least four bins and interior target")
    contrast = bins_contrast(n, 2**k)
    if contrast < target:
        return float("inf")
    return 1 + n*k*target/contrast


def bounds(n, target=.602879):
    if n < 3:
        raise ValueError("need at least three angles")
    lo = max((lower(n, target, j/100), j/100)
             for j in range(1, min(100*n, 2001)))
    hi = min((upper(n, target, k), k) for k in range(2, 40))
    return lo, hi
