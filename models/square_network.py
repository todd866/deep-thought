"""Exact identification from three-tick pair laws, with known same-sign drift."""
from fractions import Fraction as F


def scores(word):
    """Signed displacement times mean magnitude, absolute displacement, second moment."""
    if len(word) != 3 or any(b not in (0, 1) for b in word):
        raise ValueError("expected a three-bit word")
    p = tuple(word)
    return (8*int(p == (1,0,1))-12*int(p == (1,1,0)),
            4*int(p == (1,1,0)), 1-16*int(p[:2] == (1,1)))


def edge(law):
    if any(p < 0 for p in law.values()) or sum(map(F, law.values())) != 1:
        raise ValueError("expected a joint probability law")
    numerator = denominator = left = right = F(0)
    for (u,v), p in law.items():
        a,b,c = scores(u)
        x,y,z = scores(v)
        numerator += F(p)*a*x
        denominator += F(p)*b*y
        left += F(p)*c
        right += F(p)*z
    if denominator <= 0:
        raise ValueError("no simultaneous motion")
    return left, right, numerator/denominator


def solve(seconds, products):
    """Return squared means, or None where an odd cycle does not fix the scale.

    Inputs are exact positive moments from the stated model. This tests
    multiplicative consistency, not feasibility of an arbitrary probability law.
    """
    adj = {i: [] for i in seconds}
    for (i,j), p in products.items():
        if p <= 0 or i == j:
            raise ValueError("need positive products of distinct banks")
        adj[i].append((j, F(p)))
        adj[j].append((i, F(p)))
    result = {}
    for root in adj:
        if root in result:
            continue
        # m_i = coefficient_i * m_root ** sign_i
        labels = {root: (F(1), 1)}
        pending = [root]
        square = None
        while pending:
            i = pending.pop()
            a, s = labels[i]
            for j, p in adj[i]:
                if j not in labels:
                    labels[j] = p/a, -s
                    pending.append(j)
                    continue
                b, t = labels[j]
                if s != t:
                    if a*b != p:
                        raise ValueError("inconsistent even cycle")
                else:
                    candidate = p/(a*b) if s == 1 else a*b/p
                    if square is not None and square != candidate:
                        raise ValueError("incompatible odd cycles")
                    square = candidate
        for i, (a, s) in labels.items():
            value = None if square is None else a*a*square**s
            if value is not None and not value <= seconds[i] <= 2*value:
                raise ValueError("inconsistent second moment")
            result[i] = value
    return result
