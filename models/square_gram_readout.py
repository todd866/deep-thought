"""Two noisy stars of expected pair payoffs. All angles are fixed during queries."""
from math import isfinite, sqrt


def _clip(x,lo,hi):
    if not isfinite(x):
        raise ValueError("finite data required")
    return max(lo,min(hi,x))


def dot(score):
    clipped = _clip(score,.5+(sqrt(2)+1)/8,.5+sqrt(2)/4)
    sine = (8*(clipped-.5)-sqrt(2))**2-1
    return _clip(1-2*sine*sine,-1.,1.)


def _factors(n,query,eta):
    """Return pivot and regularized row factors. eta bounds absolute dot error."""
    if n<3 or not isfinite(eta) or not 0<eta<=2:
        raise ValueError("need n>=3 and a positive dot error bound at most two")
    c = [1.] + [_clip(query(0,i),-1.,1.) for i in range(1,n)]
    p = min(range(1,n),key=lambda i:abs(c[i]))
    D = 1-c[p]**2+2*eta
    a = [0.]*n
    for i in range(1,n):
        g = 1. if i==p else _clip(query(min(p,i),max(p,i)),-1.,1.)
        a[i] = _clip(g-c[i]*c[p],-D,D)

    return p,c,a,D


def gram(n,query,eta):
    """Return pivot and O(1) entry oracle for bounded dot errors."""
    p,c,a,D = _factors(n,query,eta)
    def entry(i,j):
        if i==j:
            return 1.
        return _clip(c[i]*c[j]+a[i]*(a[j]/D),-1.,1.)
    return p,entry


def from_scores(n,query,epsilon):
    """epsilon is the absolute error bound on each expected score."""
    if not isfinite(epsilon) or epsilon<=0:
        raise ValueError("need a positive finite score error bound")
    return gram(n,lambda i,j:dot(query(i,j)),min(2.,64*sqrt(2)*epsilon))


def payoff(g):
    return .5+(sqrt(2)+sqrt(1+sqrt((1-_clip(g,-1.,1.))/2)))/8
