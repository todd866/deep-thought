"""Construct a hidden unit sign vector for a list of unit sign probes.

Each integer encodes d signs, divided by sqrt(d) in the physical model.
Only the all-zero branch of an adaptive observer is needed.
"""
from math import comb


def evade(d, probes, tolerance):
    """Greedily minimize the number of bad completions, counting overlaps.

    Return a witness when the exact union bound certifies one. A failed
    bound makes no assertion about coverage.
    """
    probes = tuple(probes)
    if d < 1 or tolerance < 0 or any(not 0 <= p < 1 << d for p in probes):
        raise ValueError("invalid dimension, tolerance or probe")
    # hits[r][h] counts completions with r bits left and h differences so far.
    hits = [[int(abs(d - 2*h) > tolerance*d) for h in range(d+1)]]
    for r in range(1, d+1):
        prev = hits[-1]
        hits.append([a+b for a, b in zip(prev, prev[1:])])
    if len(probes)*hits[d][0] >= 1 << d:
        return None
    prefix = 0
    diffs = [0]*len(probes)
    for bit in range(d):
        cost = hits[d-bit-1]
        zero = [h + ((p >> bit) & 1) for p, h in zip(probes, diffs)]
        one = [2*h + 1 - z for h, z in zip(diffs, zero)]
        if sum(map(cost.__getitem__, one)) < sum(map(cost.__getitem__, zero)):
            prefix |= 1 << bit
            diffs = one
        else:
            diffs = zero
    return prefix


def bad_count(d, tolerance):
    return sum(comb(d, h) for h in range(d+1) if abs(d-2*h) > tolerance*d)
