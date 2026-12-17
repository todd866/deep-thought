"""Recover every expected payoff of fixed planar lines with linear query cost."""
from math import asin, hypot, isfinite, pi, sqrt
from models.square_gram_readout import _clip, _factors, dot, payoff
from models.square_harmonics import pair


def predict(n,query,epsilon):
    """Query ordered pairs once each, then return a constant-time payoff oracle."""
    if n<3 or not isfinite(epsilon) or epsilon<=0:
        raise ValueError("need n>=3 and a positive finite error bound")
    if epsilon>=1/1600:
        return lambda i,j: pair(0.)
    cache = {}
    def read(i,j):
        if i==j:
            return pair(0.)
        key = min(i,j),max(i,j)
        if key not in cache:
            cache[key] = _clip(query(*key),pair(0.),pair(pi/2))
        return cache[key]

    p,c,a,D = _factors(n,lambda i,j:dot(read(i,j)),64*sqrt(2)*epsilon)
    if abs(c[p])<=.95:
        s = [v/sqrt(D) for v in a]
        def chord(i,j):
            sine = min(1.,hypot(c[i]-c[j],s[i]-s[j])/2)
            return .5+(sqrt(2)+sqrt(1+sine))/8
        return chord

    def distance(i,j):
        f = min(pair(pi/6),read(i,j))
        return asin(_clip((8*(f-.5)-sqrt(2))**2-1,0.,.5))

    offsets = [0.]*n
    for sign in (1,-1):
        group = [i for i in range(n) if sign*c[i]>0]
        if group:
            endpoint = max(group,key=lambda i:distance(group[0],i))
            for i in group:
                offsets[i] = distance(endpoint,i)

    def clustered(i,j):
        if c[i]*c[j]>0:
            return pair(abs(offsets[i]-offsets[j]))
        return payoff(c[i]*c[j]+a[i]*(a[j]/D))
    return clustered
