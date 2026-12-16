"""Simultaneous one-sided bounds for balanced IID magic-square records."""
from collections import Counter
from fractions import Fraction as F
from math import isqrt
from itertools import product

if __package__:
    from .square_cap import optimum
else:
    from square_cap import optimum


def radius(n, bits):
    # Round sqrt(bits/(2*n)) upwards to a rational grid of step 1/10^9.
    scale = 10**9
    return F(1+isqrt(bits*scale**2//(2*n)), scale)


def assess(trials, alpha=F(1, 20)):
    """Each trial is (row index, column index, row triple, column triple).

    Assumes independent repetitions of a single strategy, equal positive
    counts per question pair and no selective omission. These conditions
    cannot all be checked from the record. No claim about physical dimension.
    """
    alpha = F(alpha)
    if not 0 < alpha < 1:
        raise ValueError("require 0 < alpha < 1")
    pairs, lines = Counter(), Counter()
    wins = 0
    for i, j, a, b in trials:
        if any(type(v) is not int or v not in range(3) for v in (i, j)):
            raise ValueError("invalid question")
        for side, q, h in ((0, i, a), (1, j, b)):
            if (len(h) != 3 or any(type(x) is not int or x not in (0, 1) for x in h)
                    or sum(h)%2 != side):
                raise ValueError("invalid answer")
            lines[side, q, tuple(h)] += 1
        pairs[i, j] += 1
        wins += int(a[j] == b[i])
    n = pairs[0, 0]
    if not n or any(pairs[ij] != n for ij in product(range(3), repeat=2)):
        raise ValueError("require equal positive counts for all nine pairs")
    bits = 1
    while 25 > alpha*2**bits:
        bits += 1
    cap = min(F(1), F(max(lines.values()), 3*n)+radius(3*n, bits))
    lower = max(F(0), F(wins, 9*n)-radius(9*n, bits))
    ceilings = {k: optimum(cap, k)[0] for k in range(1, 5)}
    return dict(alpha=alpha, trials=9*n, win_lower=lower, cap_upper=cap,
                ceilings=ceilings, excluded=tuple(k for k in ceilings if lower > ceilings[k]))
