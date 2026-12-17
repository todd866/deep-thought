"""Exact shared-grid coverage using just the start and midpoint, a=1/20."""
from fractions import Fraction as F
from math import isqrt


def root(x, scale=10**14):
    """Outward rational enclosure, including exact roots."""
    n = isqrt(x.numerator*scale**2//x.denominator)
    return F(n,scale), F(n+1,scale)


def score(cos2):
    lo,hi = root(1-cos2)
    l,h = root(F(2))
    return (F(1,2)+(l+root(1+lo)[0])/8,
            F(1,2)+(h+root(1+hi)[1])/8)


def endpoints(d, block):
    """Gram entries before normalization. Hidden label is unnecessary."""
    m = d//2
    active = range(block*m,(block+1)*m)
    def gram(i,j):
        # Axis, tag, probes, anchors in that order.
        def tag(k):
            return F(2)+F(k-d-1,d+1) if k>=d+2 else F(k==1)
        transverse = 0
        if i>=2 and j>=2:
            x,y = (i-2)%d,(j-2)%d
            transverse = int(x==y)
            if max(i,j)>=d+2 and x in active and y in active:
                transverse -= F(1,m)
        return 1+(tag(i)*tag(j)+transverse)/400
    norms = [gram(i,i) for i in range(2*d+2)]
    for j in range(d+2,2*d+2):
        for i in range(j):
            yield score(gram(i,j)**2/(norms[i]*norms[j]))


def covers(d):
    """Do open score intervals cover every possible boundary phase?"""
    width = F(1,10*d)
    spans = []
    for a,b in zip(endpoints(d,0),endpoints(d,1)):
        left,right = sorted((a,b))
        lo,hi = left[1],right[0]
        if lo>=hi:
            continue
        start = lo%width
        for x in (start-width,start):
            spans.append((x,x+hi-lo))
    end = F(0)
    for x,y in sorted(spans):
        if x>=end:
            break
        end = max(end,y)
    return end>width
