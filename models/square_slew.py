"""Exact continuous one-round protocols on the hexagon of legal channels."""
from fractions import Fraction as F

VERTICES = ((0,0,1),(1,0,1),(1,0,0),(1,1,0),(0,1,0),(0,1,1))


def fraction(speed,winding=1):
    if type(winding) is not int or not winding or speed < 6*abs(winding):
        raise ValueError("require nonzero integer winding and sufficient slew rate")
    return F(6*abs(winding))/F(speed)


def bound(speed,winding=1):
    a = fraction(speed,winding)
    if a<=F(1,2):
        return F(1,2)+a/4
    return F(2,3)-(1-a)**2/(12*a)


def schedule(speed,winding=1):
    """Phase length, start and end probabilities for each linear piece."""
    a = fraction(speed,winding)
    pieces = []
    for j,x in enumerate(VERTICES):
        y = VERTICES[(j+1)%6]
        mid = tuple(F(u+v,2) for u,v in zip(x,y,strict=True))
        pieces.append((a/12,x,mid))
        if j%2==0 and a<1:
            pieces.append(((1-a)/3,mid,mid))
        pieces.append((a/12,mid,y))
    if winding<0:
        pieces = [(t,y,x) for t,x,y in reversed(pieces)]
    return [(t/abs(winding),x,y) for t,x,y in pieces]*abs(winding)


def absolute(pieces,i,j,m):
    """Integral of the absolute deviation, splitting at every sign change."""
    total = F(0)
    for t,x,y in pieces:
        u,v = x[i]-x[j]-m,y[i]-y[j]-m
        total += t*(F(u*u+v*v)/(2*abs(u-v)) if u*v<0 else F(abs(u)+abs(v))/2)
    return total


def median(pieces,i,j):
    """Locate a median directly from intervals and point masses."""
    intervals = [(t,*sorted((F(x[i]-x[j]),F(y[i]-y[j])))) for t,x,y in pieces]
    breaks = sorted({v for _,lo,hi in intervals for v in (lo,hi)})
    remaining = F(1,2)
    for k,b in enumerate(breaks):
        remaining -= sum(t for t,lo,hi in intervals if lo==hi==b)
        if remaining<=0:
            return b
        slope = sum(t/(hi-lo) for t,lo,hi in intervals if lo<=b<hi)
        if slope:
            width = breaks[k+1]-b
            if remaining<=width*slope:
                return b+remaining/slope
            remaining -= width*slope
    raise ValueError("insufficient mass")
