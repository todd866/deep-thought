"""Exact decision on all words, local Shannon loss under noisy parity."""
from itertools import product
from atlas.reset_ledger import entropy


def law(n, noise):
    if n < 3 or not 0 <= noise <= .5:
        raise ValueError("require n >= 3 and noise between 0 and 1/2")
    return {w: (noise if sum(w) % 2 else 1-noise) / 2**(n-1)
            for w in product(range(2), repeat=n)}


def verifier(n, labels):
    """Labels for 00, 01, 10. Reserve 3 for the accepting state."""
    if len(labels) != 3 or 3 in labels:
        raise ValueError("need three non-accepting labels")

    def update(i, state, x):
        if i < n-2:
            return state ^ x
        if i == n-2:
            return (*labels, 3)[2*state+x]
        return int(state == 3)
    return update


def binary(p):
    return entropy((p, 1-p))


def delayed(e):
    return .75 * (binary(2/3) + binary(e) - binary((2-e)/3))


def crossover():
    lo, hi = 0., .5
    for _ in range(55):
        mid = (lo+hi)/2
        if delayed(mid) < .5:
            lo = mid
        else:
            hi = mid
    return (lo+hi)/2
