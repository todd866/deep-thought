"""Exact three-trial certificate. A pair (a,b) denotes a+b*t at the small root
of 4*t*t-39*t+15. All dynamic-programming rewards are scaled by 9-t.
"""
from fractions import Fraction as F
from itertools import product

SWITCH = "3232323"
PROBE = "5252353"
TESTS = ((0,), (1,), (2,), (3,), (0, 2), (0, 3))
SIGNS = tuple(product((1, -1), repeat=2))


def nonnegative(pair):
    """Sign of (8a+39b - b sqrt(1281))/8 by integer/rational comparison."""
    a, b = pair
    u = 8*a + 39*b
    if b == 0:
        return u >= 0
    if b > 0:
        return u >= 0 and u*u >= 1281*b*b
    return u >= 0 or u*u <= 1281*b*b


def reward(history, test):
    """Sum over four signed diagonal states, including path probabilities.

    Each path has at most two observations. Represent its probability as a
    quadratic in x=sqrt(t). Odd powers cancel in the signed sum.
    """
    total = [0]*5
    for l, r in SIGNS:
        slopes = (l, -l, r, -r)
        path = [1]
        for previous, hit in history:
            group = TESTS[previous]
            a, b = len(group), sum(slopes[j] for j in group)
            if not hit:
                a, b = 4-a, -b
            path = [a*u+b*v for u, v in zip(path+[0], [0]+path)]
        if test < 4:
            value = [3, -2*slopes[test], -1]
        elif sum(slopes[j] for j in TESTS[test]) == 0:
            value = [9, 0, -10, 0, 1]
        else:
            continue
        # For a mixed test only even powers of the path contribute after
        # summation. Keep degree six until after cancellation.
        if len(total) < len(path)+len(value)-1:
            total += [0]*(len(path)+len(value)-1-len(total))
        for i, u in enumerate(path):
            for j, v in enumerate(value):
                total[i+j] += u*v
    assert not any(total[1::2])
    poly = list(map(F, total[::2]))
    while len(poly) > 2:
        high = poly.pop()
        poly[-1] += 39*high/4
        poly[-2] -= 15*high/4
    return tuple(v/4**len(history) for v in poly)


def optimum(history=()):
    best, tree = (0, 0), ""
    for test in range(6):
        a, b = reward(history, test)
        name = str(test)
        if len(history) < 2:
            for hit in (True, False):
                (p, q), branch = optimum(history+((test, hit),))
                a, b, name = a+p, b+q, name+branch
        if nonnegative((a-best[0], b-best[1])):
            best, tree = (a, b), name
    return best, tree


if __name__ == "__main__":
    print(optimum())
