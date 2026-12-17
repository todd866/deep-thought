"""Vector cue game with one freely chosen leaf for each neighbor."""
from math import fsum, hypot, isfinite, sqrt


def dot(u,v):
    return fsum(a*b for a,b in zip(u,v,strict=True))


def add(u,v,sign=1):
    return tuple(a+sign*b for a,b in zip(u,v,strict=True))


def unit(v):
    length = hypot(*v)
    if not length:
        raise ValueError("zero direction")
    return tuple(a/length for a in v)


def optimal(u,v):
    """Optimized payoff for unit centers, also valid at parallel centers."""
    sine = sqrt(max(0.,1-dot(u,v)**2))
    return .5+(sqrt(2)+sqrt(1+sine))/8


def achieved(u,v):
    """Evaluate the strategy using the two Alice signs and two free leaves."""
    plus,minus = add(u,v),add(u,v,-1)
    def perpendicular():
        if len(u)<2:
            raise ValueError("need at least two dimensions")
        j = min(range(len(u)),key=lambda i:abs(u[i]))
        return unit([float(i==j)-u[j]*a for i,a in enumerate(u)])
    s = unit(plus) if hypot(*plus) else perpendicular()
    t = unit(minus) if hypot(*minus) else perpendicular()
    # w is the leaf used for the first question under the second cue.
    w,z = unit(add(s,t)),unit(add(s,t,-1))
    a,b = add(u,w),add(v,z)
    return .5+(dot(s,add(a,b))+dot(t,add(a,b,-1)))/16


def realize(n,matching,delta):
    """Each matched edge lowers the orthogonal score by exactly 3 delta."""
    if n<2 or not isfinite(delta) or not 0<24*delta<sqrt(2)-1:
        raise ValueError("invalid size or payoff drop")
    sine = (sqrt(2)-24*delta)**2-1
    cosine = sqrt(1-sine*sine)
    vectors = [[float(i==j) for j in range(n)] for i in range(n)]
    used = set()
    for i,j in matching:
        if not 0<=i<j<n or i in used or j in used:
            raise ValueError("expected disjoint increasing pairs")
        used.update((i,j))
        vectors[j][i] = cosine
        vectors[j][j] = sine
    return vectors


def near_lock(n,matching,delta):
    """A common cone about the all-ones direction. Partners share one vector."""
    rho = 64*delta
    if n<2 or not 0<rho<=.6:
        raise ValueError("invalid size or cone radius")
    a = (sqrt(1-rho*rho+rho*rho/n)-rho/sqrt(n))/sqrt(n)
    centers = [[a+rho*float(i==j) for j in range(n)] for i in range(n)]
    used = set()
    for i,j in matching:
        if not 0<=i<j<n or i in used or j in used:
            raise ValueError("expected disjoint increasing pairs")
        used.update((i,j))
        centers[j] = centers[i].copy()
    return centers
