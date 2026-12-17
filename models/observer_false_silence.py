"""False silence independently replaces a firing with probability p."""
from fractions import Fraction as F


def counter(n, p):
    """Accuracy of the zero/one/many rule, uniform prior."""
    if not 0 <= p <= 1 or n < 0:
        raise ValueError
    u = 1-F(p)
    zero = [(u*x/6)**n for x in (4,5,6)]
    one1 = (6-4*u)*(F(3,4)**n-F(2,3)**n)*2*u**(n-1) if n and u else 0
    one2 = (6-5*u)*(1-F(5,6)**n)*u**(n-1) if n and u else 0
    if n == 1 and not u:
        one1 = one2 = F(1)
    return (1-zero[0]-one1+one2+zero[2])/3


def count_accuracy(n, p):
    """Use radius three throughout, retaining the total silence count."""
    from math import comb
    if not 0 <= p <= 1 or n < 0:
        raise ValueError
    fire = [(1-F(p))*x/6 for x in (4,5,6)]
    return sum(comb(n,k)*max(q**k*(1-q)**(n-k) for q in fire)
               for k in range(n+1))/3
