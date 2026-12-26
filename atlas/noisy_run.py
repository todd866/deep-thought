"""Exact finite-record certificates for a noisy repeating zero marker."""
from fractions import Fraction as F
from math import comb
from atlas.phase_run import overlap


def masses(n, p):
    return [comb(n, i)*p**i*(1-p)**(n-i) for i in range(n+1)]


def correct(m, copies, flip):
    """Smallest ones count wins, with fair ties among tied residues."""
    if m < 2 or copies < 1 or not 0 <= flip <= 1:
        raise ValueError("invalid marker experiment")
    marker = masses(copies, F(flip))
    others = marker[::-1]
    # Average over how many other residues tie the true marker.
    total = F(0)
    above = F(1)
    for weight, tie in zip(marker, others):
        above -= tie
        total += weight * sum(F(comb(m-1, j), j+1)*tie**j*above**(m-1-j)
                              for j in range(m))
    return total


def certificate(m, r, copies, flip, trials):
    if trials < 1:
        raise ValueError("need a positive number of trials")
    d = correct(m, copies, flip)
    a = d**(m+1) + (m-1)*((1-d)/(m-1))**(m+1)
    b = overlap(m, r)
    gap = F(0)
    best = (gap, trials+1)
    for k, (u, v) in enumerate(zip(masses(trials, a), masses(trials, b))):
        gap += v-u
        best = max(best, (gap, k+1))
    return (m*copies+1)*(m+1)*trials, best[1], best[0]
