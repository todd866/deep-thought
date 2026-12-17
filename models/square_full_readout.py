"""Adaptive exact-payoff reconstruction near a uniformly spaced labeled lock."""
from math import atan2, fsum, gcd, pi, sqrt


def threshold(n):
    if n < 3:
        raise ValueError("need three or more lines")
    return pi*(1-gcd(n,2)/n)/4


def witness(n,r):
    """Two distinct centered preparations at or above the reflection threshold."""
    limit = threshold(n)
    if not limit <= r < pi/4:
        raise ValueError("expected threshold <= radius < pi/4")
    m = n//gcd(n,2)
    center = [limit-pi*((2*i//gcd(n,2))%m)/(2*m) for i in range(n)]
    order = sorted(range(n),key=lambda i:abs(center[i]))
    i,j = order[:2]
    slack = r-abs(center[j])
    if r == limit and n <= 4:
        raise ValueError("no distinct pair at this endpoint")
    a,b = center.copy(),center.copy()
    a[i] += slack/2
    a[j] -= slack/2
    b[i] -= slack/2
    b[j] += slack/2
    return tuple(a),tuple(b)


def _dot(score):
    sine = (8*(score-.5)-sqrt(2))**2-1
    if not -1e-12 <= sine <= 1+1e-12:
        raise ValueError("invalid pair score")
    return 1-2*min(1.,max(0.,sine))**2


def candidates(n,r,query,tol=1e-8):
    """Assumes exact model data. Return compatible lifts up to rounding.
    The callable receives ordered indices i<j. Near collinearity is ill-conditioned.
    """
    if n<3 or not 0<=r<pi/4:
        raise ValueError("need n>=3 and 0<=radius<pi/4")
    c = [1.] + [_dot(query(0,i)) for i in range(1,n)]
    p = min(range(1,n),key=lambda i:abs(c[i]))
    height = sqrt(max(0.,1-c[p]**2))
    s = [0.]*n
    if height > 1e-7:
        s[p] = height
        for i in range(1,n):
            if i != p:
                s[i] = (_dot(query(min(p,i),max(p,i)))-c[i]*c[p])/height
    out = []
    for sign in (1,-1):
        offsets = [(atan2(sign*b,a)/2-i*pi/n+pi/2)%pi-pi/2
                   for i,(a,b) in enumerate(zip(c,s))]
        mean = fsum(offsets)/n
        x = tuple(v-mean for v in offsets)
        if max(map(abs,x)) <= r+tol and not any(
                max(abs(a-b) for a,b in zip(x,y))<=tol for y in out):
            out.append(x)
    return out
