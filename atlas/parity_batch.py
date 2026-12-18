"""Deterministic interval conversion and a small-batch distribution audit."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import log2, exp
from atlas.parity_ledger import binary, law
from atlas.reset_ledger import entropy


def tape(history, rate):
    """Map a binary decision word's left CDF endpoint into a target word."""
    if not isinstance(rate, Fraction) or not 0 <= rate <= 1:
        raise ValueError("use an exact rational rate in [0,1]")
    lo, width = 0, 1
    for d in history:
        lo = 4*lo + 3*d*width
        width *= 1 if d else 3
    u = Fraction(lo, 4**len(history))
    out = []
    for _ in range(len(history)//3):
        bit = int(u >= 1-rate)
        out.append(bit)
        u = (u-(1-rate))/rate if bit else u/(1-rate)
    return tuple(out)


def distribution(m, rate):
    out = Counter()
    for word in product(range(2), repeat=m):
        out[tape(word, rate)] += Fraction(3**(m-sum(word)), 4**m)
    return out


def overhead(m):
    """Uniform upper bound per deployed block, for an exact target rate."""
    if m < 1:
        raise ValueError("positive batch required")
    delta = 2.**(m//3 + m*log2(.75)) + exp(-m/72)
    return log2(m+1)/m + 3*(binary(delta)+delta if delta < .5 else 1.)


def audit(m, rate, e):
    """Adjusted charges including the visible queue, count and history."""
    dist = Counter({((), 0, t): float(p) for t, p in distribution(m, rate).items()})
    words = law(3, e)
    charges = []
    for _ in range(m):
        tables = [Counter() for _ in range(4)]
        nxt = Counter()
        for (hist, count, bits), prob in dist.items():
            for (p, y, z), mass in words.items():
                d, pop = p & y, (1-p) & y
                edge = (bits[0] if bits else 0) if pop else p & (1-y)
                state = (hist+(d,), count+pop, bits[pop:])
                mid = (state, edge)
                w = prob*mass
                nxt[state] += w
                for table, key in zip(tables, ((mid,y), (mid,z), (state,z), state)):
                    table[key] += w
        sy, sz, tz, t = [entropy(c.values()) for c in tables]
        charges.append(2 - sy + sz - tz + t)
        dist = nxt
    return charges
