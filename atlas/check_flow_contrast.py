"""Exact branch enumeration for the shared and independently drawn controls."""
from fractions import Fraction as F
from itertools import product
from math import prod


def experiment(direction, shared):
    source = [(F(-direction), F(1, 3)), (F(direction, 2), F(2, 3))]
    branches = []
    for draw in product(source, repeat=1 if shared else 3):
        us = [u for u, _ in draw] * (3 if shared else 1)
        for signs in product((-1, 1), repeat=3):
            w = prod(p for _, p in draw) * prod((1+s*u)/2 for s, u in zip(signs, us))
            branches.append((prod(signs), w))
    assert sum(w for _, w in branches) == 1

    def echo(ref):
        rows = branches if not ref else [(s, p/2) for s, p in branches] + [(ref, F(1, 2))]
        return sum(p*q for s, p in rows for t, q in rows if s == t)

    return echo(0), echo(1) - echo(-1)


if __name__ == "__main__":
    for sign in (1, -1):
        shared = experiment(sign, True)
        fresh = experiment(sign, False)
        assert shared == (F(17, 32), F(-sign, 8))
        assert fresh == (F(1, 2), 0)
        print(sign, "same", shared, "fresh", fresh)
