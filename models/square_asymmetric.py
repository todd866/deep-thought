"""Rational enclosures for the one-sided reply-menu proof."""
from collections import Counter
from fractions import Fraction as F
from itertools import product


def patterns():
    # Each binary column is constant or fixed at one of three intersections.
    return Counter(tuple(sorted(sum(f >= 0 and f != row for f in fixed)
                                for row in range(3)))
                   for fixed in product(range(-1,3),repeat=3))


def margins(c2, c_upper, cutoff, target):
    """Positive margins certify the exceptional-row bounds at a breakpoint."""
    d = cutoff**2
    p = (1-d)/2
    if not (0 < d < 1 and c_upper**2 >= c2 and target >= 2):
        raise ValueError('invalid enclosure')
    return {
        'small branch': (1-d)**2 - c2*d,
        'small zero': target-2*c_upper-F(1,2),
        'small endpoint': target-2*c_upper-p-c2*d/(4*p),
        'same triple': target-6*p,
        'different triples': (target-p)**2-p*p-4*c2,
        'one axis': target**2-1-4*c2,
    }


def certificates():
    # c2 is an upper bound on c squared. target is a lower bound on
    # (optimal correlation sum minus the three certain cells)/2.
    lo2,hi2 = F(14142,10000),F(14143,10000)
    lo3,hi3 = F(173205,100000),F(173206,100000)
    if not lo2**2 < 2 < hi2**2 or not lo3**2 < 3 < hi3**2:
        raise ArithmeticError("root bracket")
    low, high = F(8446,10000),F(845,1000)
    if not low*(3*hi3-2*lo2) < 2 < high*(3*lo3-2*hi2):
        raise ArithmeticError("crossing bracket")
    return [margins(F(1,2),F(708,1000),F(3,5),F(2)),
            margins(high**2,high,F(11,20),1+lo2*low),
            margins(F(1),F(1),F(11,20),3*lo3/2)]


if __name__ == '__main__':
    print(patterns())
    for row in certificates():
        print(min(row.values()))
