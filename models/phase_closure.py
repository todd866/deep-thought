"""Drift-invariant ternary experiment on three forward phase readings.

All inputs are in turns. Supply two independent uniform sensor offsets per
trial to implement the analytical protocol. No sensor uses another's reading.
"""
from fractions import Fraction as F
from math import comb


def weights(k):
    if type(k) is not int or k < 2:
        raise ValueError("width must be an integer of at least two")
    return 1, -(k+1), k


def closure(k, phases):
    a, b, c = phases
    return sum(w*F(x) for w, x in zip(weights(k), (a, b, c))) % 1


def symbols(k, phases, p, q):
    a, b, c = phases
    p, q = F(p), F(q)
    return tuple(int((3*(w*F(x)+s)+F(1, 2))//1)%3
                 for w, x, s in zip(weights(k), (a, b, c), (p, q, -p-q)))


def match_probability(delta):
    """Conditional on the weighted phase sum before randomized offsets."""
    t = F(delta)%1
    r = 3*min(t, 1-t)
    if r <= F(1, 2):
        return F(3, 4)-r*r
    return (F(3, 2)-r)**2/2


def errors(n, threshold, continuous=F(1, 3), finite=F(3, 4)):
    """False finite and false continuous rates for independent trials."""
    if not 1 <= threshold <= n or not 0 <= continuous < finite <= 1:
        raise ValueError("invalid trial count, threshold or match probabilities")
    def prob(p, i):
        return comb(n, i)*p**i*(1-p)**(n-i)
    return (sum(prob(continuous, i) for i in range(threshold, n+1)),
            sum(prob(finite, i) for i in range(threshold)))


if __name__ == "__main__":
    for p in errors(16, 9):
        print(p, f"{float(p):.6%}")
