"""Fixed-horizon triple CHSH test for a sequence of planar qubit frames."""
from fractions import Fraction as F
from math import comb, sqrt

N, K = 8000, 6787
PLANAR_UPPER = F(841507, 10**6)
IDEAL_LOWER = F(853553, 10**6)


def tail(n,k,p):
    """Exact binomial upper tail for rational p, with inclusive threshold k."""
    if type(n) is not int or type(k) is not int or n < 0 or not 0 <= p <= 1:
        raise ValueError("invalid binomial inputs")
    if k <= 0:
        return F(1)
    if k > n:
        return F(0)
    p = F(p)
    a,b = p.numerator,p.denominator
    if a == b:
        return F(1)
    term = comb(n,k)*a**k*(b-a)**(n-k)
    total = term
    for j in range(k,n):
        term = term*(n-j)*a//((j+1)*(b-a))
        total += term
    return F(total,b**n)


def p_upper(wins, n=N):
    if type(wins) is not int or not 0 <= wins <= n:
        raise ValueError("count every trial")
    return tail(n,wins,PLANAR_UPPER)


def pair_score(r):
    if not -1 <= r <= 1:
        raise ValueError("invalid dot product")
    return (sqrt(2+2*r)+sqrt(2-2*r))/2


def det_floor(p):
    """Mean squared volume from a lower bound on mean conditional success."""
    p = F(p)
    if p < 0 or (4*p-2)**2 > 2 and p > F(1,2):
        raise ValueError("invalid success bound")
    if p <= F(3,4):
        return F(0)
    return max(F(0),4*((4*p-2)**2-1)**2-3)


if __name__ == "__main__":
    print("trials",N,"reject at",K)
    print("size at most",float(p_upper(K)))
    print("ideal power at least",float(tail(N,K,IDEAL_LOWER)))
