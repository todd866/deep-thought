"""A two-phase winding change with nominal message privacy throughout."""
from fractions import Fraction as F
from itertools import combinations

if __package__:
    from .square_slew import VERTICES
else:
    from square_slew import VERTICES


def mix(x,y,t):
    return tuple((1-t)*a+t*b for a,b in zip(x,y,strict=True))


def rate(L):
    if L<24:
        raise ValueError("the two circuits require L at least 24")
    return F(L)/2


def level(L,y,s):
    b = rate(L)
    y = F(y)%1
    return min(F(1),max(F(0),b*(s-min(y,1-y))))


def segments(L,t):
    a = rate(L)
    for j in range(6):
        x = mix(VERTICES[j],VERTICES[-j%6],t)
        y = mix(VERTICES[(j+1)%6],VERTICES[(-j-1)%6],t)
        yield 1/a,x,y
    for j,x in enumerate(VERTICES):
        yield (1-6/a)/6,x,VERTICES[(j+1)%6]


def line_loss(x,y):
    """Integrate the optimal loss on a linear probability segment."""
    cuts = {F(0),F(1)}
    for i,j in combinations(range(3),2):
        u,v = x[i]-x[j],y[i]-y[j]
        if u!=v and 0<F(u)/(u-v)<1:
            cuts.add(F(u)/(u-v))
    cuts = sorted(cuts)
    loss = F(0)
    for a,b in zip(cuts,cuts[1:]):
        p = mix(x,y,(a+b)/2)
        loss += (b-a)*(1-max(p)+min(p))/9
    return loss


def slice_loss(L,t):
    return sum(width*line_loss(x,y) for width,x,y in segments(L,F(t)))


def mean_loss(L,s):
    """Integrate over the second phase by quadratic quadrature per piece."""
    b = rate(L)
    s = F(s)
    half = F(1,2)
    cuts = sorted({F(0),half}|{s-t/b for t in (0,half,1) if 0<s-t/b<half})
    def value(y):
        return slice_loss(L,level(L,y,s))
    return sum((v-u)*(value(u)+4*value((u+v)/2)+value(v))/3
               for u,v in zip(cuts,cuts[1:]))


def peak(L):
    rate(L)
    return F(32,27)/L**2


def lower(L):
    if L<1:
        raise ValueError("require L at least one")
    return F(1,144)/(L*(L+1))
