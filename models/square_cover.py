"""A smooth labeled score loop with a two-valued hidden lift."""
from itertools import combinations
from math import cos, sin, pi, sqrt
from models.square_matching import dot, optimal, unit


def configuration(u,a=1/20):
    """The order is axis, tag, d probes, d moving anchors, hidden line."""
    d = len(u)
    if d<2 or abs(dot(u,u)-1)>1e-10 or not 0<a<=1/16:
        raise ValueError("need a unit vector of dimension >=2 and 0<a<=1/16")
    def line(t,v):
        return unit((1.,a*t)+tuple(a*x for x in v))
    zero = (0.,)*d
    basis = [tuple(float(i==j) for j in range(d)) for i in range(d)]
    anchors = [line(2+(i+1)/(d+1),[x-u[i]*y for x,y in zip(e,u)])
               for i,e in enumerate(basis)]
    return [line(0,zero),line(1,zero)]+[line(0,e) for e in basis]+anchors+[line(4,u)]


def record(u,a=1/20):
    lines = configuration(u,a)
    return {(i,j):optimal(lines[i],lines[j]) for i,j in combinations(range(len(lines)),2)
            if not (2<=i<2+len(u) and j==len(lines)-1)}


def _positive_dot(f):
    s = (8*(f-.5)-sqrt(2))**2-1
    return sqrt(max(0.,1-s*s))


def local_lift(scores,d,a=1/20):
    """Assume a record on the exact model image. Choose a stable local chart."""
    def column(i):
        j = 2+d+i
        base = _positive_dot(scores[0,j])
        return tuple(float(i==k)-(_positive_dot(scores[2+k,j])*sqrt(1+a*a)/base-1)/(a*a)
                     for k in range(d))
    pivot = max(range(d),key=lambda i:column(i)[i])
    return pivot,unit(column(pivot))


def transport(samples,d,a=1/20):
    """Follow nearby branches, assuming successive true lifts have positive dot."""
    path = []
    for scores in samples:
        _,v = local_lift(scores,d,a)
        if path:
            alignment = dot(path[-1],v)
            if abs(alignment)<1e-9:
                raise ValueError("ambiguous orthogonal step")
            if alignment<0:
                v = tuple(-x for x in v)
        path.append(v)
    return path


def loop(t):
    return cos(pi*t),sin(pi*t)
