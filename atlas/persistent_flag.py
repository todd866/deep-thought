"""Exact path checks for a class bit inferred from a finite Markov register."""
from collections import defaultdict
from fractions import Fraction as F
from atlas.reset_ledger import entropy
from atlas.stream_cost import A, binary, radius
from math import log


def paths(kernels, blank=0):
    law = {(blank,): F(1)}
    for kernel in kernels:
        nxt = {}
        for path, mass in law.items():
            row = kernel[path[-1]]
            if sum(row) != 1 or min(row) < 0:
                raise ValueError("invalid transition probabilities")
            for i, p in enumerate(row):
                if p:
                    nxt[path+(i,)] = mass*p
        law = nxt
    return law


def decode(kernels, j, k):
    """Predict transition k's small-cell indicator from states j,...,k-1."""
    m = len(kernels)
    if not 1 <= j < k <= m:
        raise ValueError("require 1 <= j < k <= m")
    law = paths(kernels)

    def tag(path, i):
        p = kernels[i-1][path[i-1]][path[i]]
        return m*p**4 <= 1

    posterior = defaultdict(lambda: [F(0), F(0)])
    for path, mass in law.items():
        for i in range(j, k):
            posterior[i, path[i]][tag(path, k)] += mass
    guess = {key: one > zero for key, (zero, one) in posterior.items()}
    first = defaultdict(F)
    wrong = defaultdict(F)
    end = F(0)
    for path, mass in law.items():
        bad = tag(path, j) != tag(path, k)
        if bad:
            end += mass
        for i in range(j, k):
            if guess[i, path[i]] != tag(path, j):
                first[i] += mass
                if bad:
                    wrong[i] += mass
                break
    return first, wrong, end


def entropy_split(kernels):
    law = paths(kernels)
    states = [defaultdict(F) for _ in range(len(kernels)+1)]
    pairs = [defaultdict(F) for _ in kernels]
    for path, mass in law.items():
        for i, state in enumerate(path):
            states[i][state] += mass
            if i:
                pairs[i-1][path[i-1],state] += mass
    h = [entropy(p.values()) for p in states]
    shared = sum(h[i]+h[i+1]-entropy(pair.values()) for i,pair in enumerate(pairs))
    return entropy(law.values()), sum(h), shared


def asymptotic_cost(n, contrast):
    """Asymptotic expression, not a finite lower bound."""
    alpha = contrast/A
    if not 0 < alpha < 1:
        raise ValueError("contrast outside the open interval")
    return alpha*radius(n)/log(2)+binary(alpha)
