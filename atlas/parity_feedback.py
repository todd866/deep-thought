"""Integer products for Shannon loss comparisons at noise 1/5."""
from collections import Counter
from fractions import Fraction
from math import prod, log2
from itertools import product


def partitions(n):
    if not n:
        yield ()
        return
    for a in partitions(n-1):
        for i in range(max(a, default=-1)+2):
            yield a+(i,)


def mass_power(table):
    return prod(k**k for k in table.values())


def ratio(weights, labels):
    """2^(W times update loss), W = 20 sum(weights). No reset."""
    old_y, new_y, old_z, new_z = (Counter() for _ in range(4))
    for t, p, y, z in product(range(2), repeat=4):
        w = weights[t] * (1 if p ^ y ^ z else 4)
        if not w:
            continue
        d = p & y
        s = (d, 0 if d else labels[2*(2*p+y)+t])
        old_y[t, p, y] += w
        new_y[s, y] += w
        old_z[s, z] += w
        new_z[d, z] += w
    return Fraction(mass_power(new_y)*mass_power(new_z),
                    mass_power(old_y)*mass_power(old_z))


def best(weights):
    return min((ratio(weights, a), a) for a in partitions(6))


def bits(weights, value):
    return (log2(value.numerator)-log2(value.denominator))/(20*sum(weights))


REUSE = (0, 0, 0, 1, 1, 1)
