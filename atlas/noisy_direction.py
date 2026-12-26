"""Exact channel budgets for the balanced history sampler."""
from fractions import Fraction as F
from math import comb


def error(n, q):
    """Repetition with an unbiased tie. n=0 amounts to guessing."""
    q = F(q)
    if n < 0 or not 0 <= q <= F(1,2):
        raise ValueError("need n >= 0 and 0 <= q <= 1/2")
    a,b = q.numerator,q.denominator
    return F(sum((1 if 2*i==n else 2)*comb(n,i)*a**i*(b-a)**(n-i)
                 for i in range((n+1)//2,n+1)), 2*b**n)


def budget(q, limit=1001):
    """Minimum copies and extra reversal probability within the exact search cap."""
    q = F(q)
    if q == F(1,2):
        return None
    if limit < 1:
        raise ValueError("positive search limit required")
    # The majority error is nonincreasing and even sizes repeat the preceding odd.
    lo,hi = -1,(limit-1)//2
    while hi-lo > 1:
        mid = (lo+hi)//2
        if error(2*mid+1,q) <= F(1,3):
            hi = mid
        else:
            lo = mid
    n = 2*hi+1
    p = error(n,q)
    if p > F(1,3):
        raise OverflowError("increase the exact search limit")
    return n,(F(1,3)-p)/(1-2*p)


if __name__ == "__main__":
    for q in (F(0), F(1,4), F(1,3), F(7,20), F(2,5), F(9,20), F(49,100)):
        n,extra = budget(q)
        print(q,n,float(error(n,q)),float(extra))
