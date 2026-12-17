"""One Bell-pair row. Prices are in correlation units, not probabilities."""
from fractions import Fraction as F
from math import sqrt


def menu_squares(r):
    """Best squared row correlations with at most two, three, four words."""
    if not -F(1,2) <= r <= 1:
        raise ValueError("infeasible equiangular Gram matrix")
    b, h = F(8,3)*(1-r), F(16,3)*(1+2*r)
    two = max(3*b, b+h)/4
    three = b if h <= 2*b else (b+h)**2/(4*h+b)
    four = b if h <= b else (b+h)**2/(4*h)
    return two, three, four


def choose(r, price):
    """Pay per enabled word beyond two. Ties favor the smaller menu."""
    if price < 0:
        raise ValueError("negative charge")
    return max(range(2,5), key=lambda k: sqrt(menu_squares(r)[k-2])-(k-2)*price)


def apex_cost(r, charge):
    """Optimal net correlation and apex frequency under a per-use fee."""
    if charge < 0 or not -0.5 <= r <= 1:
        raise ValueError("invalid fee or tilt")
    b, h = 8*(1-r)/3, sqrt(16*(1+2*r)/3)
    d = h-charge
    if d <= sqrt(b):
        return sqrt(b), 0
    return (d*d+b)/(2*d), (1-b/(d*d))/2
