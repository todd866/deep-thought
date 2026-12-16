"""Exact classical magic-square envelope under a cap on each local answer.

A group is a set of card indices. Share a group, then draw cards privately
in proportion to mass. See CAP.md for the matching analytical upper bound.
"""
from fractions import Fraction as F
from itertools import product


def partitions(n, k):
    """Restricted growth strings as unlabeled partitions of at most four cards."""
    for tail in product(range(min(k, n)), repeat=n-1):
        ids = (0,) + tail
        if all(ids[i] <= 1+max(ids[:i]) for i in range(1, n)):
            yield tuple(tuple(i for i, label in enumerate(ids) if label == g)
                        for g in range(1+max(ids)))


def contribution(c, w):
    """Weighted sum of nine correlations for a seed of mass w."""
    if w <= c:
        return 7*w
    if w <= 2*c:
        return 3*w + 4*(2*c-w)**2/w
    if w <= 3*c:
        return (3*(4*c-w)**2 + 4*(w-2*c)**2)/w
    return 7*(4*c-w)**2/w


def optimum(cap, labels):
    c = F(cap)
    if not F(1, 4) <= c <= 1 or not isinstance(labels, int) or labels < 1:
        raise ValueError("use 1/4 <= cap <= 1 and a positive integral label count")
    count = 1//c
    cards = (c,)*count
    if count*c < 1:
        cards += (1-count*c,)
    def payoff(groups):
        return (9+sum(contribution(c, sum(cards[i] for i in g)) for g in groups))/18
    groups = max(partitions(len(cards), labels), key=payoff)
    return payoff(groups), cards, groups


def keys(groups):
    """Place the two largest cards of each nonsingleton on a common first bit."""
    order = [i for g in sorted(groups, key=len, reverse=True) for i in g]
    return {card: key for key, card in enumerate(order)}


def draws(cards, groups):
    key = keys(groups)
    for g in groups:
        mass = sum(cards[i] for i in g)
        for i, j in product(g, repeat=2):
            yield key[i], key[j], cards[i]*cards[j]/mass


if __name__ == "__main__":
    print("answer cap   1 label   2 labels   3 labels   4 labels")
    for c in (F(1, 4), F(13, 50), F(3, 10), F(1, 3), F(2, 5), F(1, 2), F(1)):
        print(f"{float(c):10.3%}", *(f"{float(optimum(c,k)[0]):10.3%}" for k in range(1, 5)))
