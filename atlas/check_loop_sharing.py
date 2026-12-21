"""Direct small ensembles and rigorous rational bounds for large thresholds."""
from fractions import Fraction as F
from itertools import product
from math import prod


def check(n, q, r):
    words = list(product(range(2), repeat=n))
    for x in words:
        weights = [prod(1+q*(x[i] == (s[i]^s[(i+1)%n])) for i in range(n))
                   for s in words]
        sign = (-1)**sum(x)
        w = (q+1)**r
        assert sum(v**r for v in weights) == (w+1)**n + sign*(w-1)**n
        assert sum(prod(v) for v in product(weights, repeat=r)) == (
            (q+2)**n + sign*q**n)**r


def atanh_bounds(x, terms):
    # Positive series with a geometric majorant on its remaining terms.
    lo = sum(x**(2*i+1)/(2*i+1) for i in range(terms))
    return lo, lo + x**(2*terms+1)/((2*terms+1)*(1-x*x))


def threshold(n, q):
    # Need r atanh((q/(q+2))^n) >= atanh(1/2).
    a,b = atanh_bounds(F(1,2), 48)
    c,d = atanh_bounds(F(q,q+2)**n, 16)
    copies = int(a/d)+1
    assert (copies-1)*d < a and copies*c >= b
    r = 1
    while True:
        w = (q+1)**r
        if 2*(w-1)**n >= (w+1)**n:
            return r, copies
        r += 1


if __name__ == "__main__":
    for n,q,r in product(range(3,6), (0,1,8), range(1,4)):
        check(n,q,r)
    for n in (3,10,30,50,100):
        shared, separate = threshold(n,8)
        print(n, shared, separate)
        if n <= 30:
            a,b = 10**n+8**n, 10**n-8**n
            assert a**separate >= 3*b**separate
            assert a**(separate-1) < 3*b**(separate-1)
