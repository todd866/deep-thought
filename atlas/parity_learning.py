"""IID parity blocks with a retained error counter and per-block output reset."""
from collections import defaultdict
from math import log2, sqrt
from atlas.parity_ledger import binary, crossover, delayed
from atlas.reset_ledger import entropy


def train_step(counts, e):
    """Enumerate (old state, new state, last symbol) before clearing D."""
    triples, pairs, nxt = defaultdict(float), defaultdict(float), defaultdict(float)
    for c, mass in enumerate(counts):
        for p in range(2):
            for y in range(2):
                d, q = p & y, p ^ y
                for error, prob in enumerate((1-e, e)):
                    z = q ^ error
                    old, new = (c, d, q), (c+error, d)
                    weight = mass * prob / 4
                    triples[old, new, z] += weight
                    pairs[new, z] += weight
                    nxt[c+error] += weight
    loss = entropy(triples.values()) - entropy(pairs.values())
    return [nxt[i] for i in range(len(counts)+1)], loss


def costs(n, m, e):
    """Return expected total, known-rate repeated benchmark and excess bound."""
    if not 1 <= m <= n or not 0 <= e <= .5:
        raise ValueError("require 1 <= training <= blocks and 0 <= noise <= .5")
    cut, g = crossover(), delayed(e)
    counts, training = [1.], 0.
    for _ in range(m):
        counts, loss = train_step(counts, e)
        training += loss
    policy = sum(prob * (g if c/m <= cut else .5)
                 for c, prob in enumerate(counts))
    total = n*binary(.25) + training + (n-m)*policy + entropy(counts)
    benchmark = n*(binary(.25) + min(.5, g))
    bound = m*max(0., g-.5) + log2(m+1) + (n-m)/(4*cut*sqrt(m))
    return total, benchmark, bound
