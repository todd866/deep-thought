"""A common 19-tick phase list for m=16 and m=17."""
from fractions import Fraction as F
from functools import lru_cache
from .observer_compact import _candidate, check_sine, dot, sine, UNIT
from .observer_period import returning_origin
from .observer_vertex import gain

PHASES = tuple(returning_origin(19)+F(j,19) for j in range(19))
TAIL = F(1,3*4**17)


@lru_cache(None)
def inverse_check():
    check_sine()
    if any(((4**9-1)*t).denominator != 1 for t in PHASES):
        raise ArithmeticError("tail does not repeat")
    matrix = tuple(tuple(sine(t)*sine(t*2**j) for j in range(18)) for t in PHASES)
    cols = tuple(zip(*matrix))
    proposal = _candidate([[dot(x,y) for y in cols] for x in cols])
    inverse = tuple(tuple(F(round(dot(x,y)*2**52),2**52) for y in matrix)
                    for x in proposal)
    defect = sum(abs(dot(row,col)-(i==j))*(F(1,4**j)+TAIL)
                 for i,row in enumerate(inverse) for j,col in enumerate(cols))
    return inverse,gain(inverse),defect


def design(m):
    if m not in (16,17):
        raise ValueError("benchmark covers m=16 and m=17")
    inverse,g,defect = inverse_check()
    eps = F(1,4**m)
    drift = eps/(64 if m == 16 else 256)
    margin = drift+eps*(F(1,768)+F(1,1024)+F(1,8192))+6*UNIT
    bound = g*margin+defect+2*TAIL
    if bound > eps:
        raise ArithmeticError("budget exceeded")
    return inverse,bound,drift


def recover(m,ask):
    inverse,_,_ = design(m)
    data = []
    for t in PHASES:
        mid,width = F(0),F(4)
        for _ in range(2*m+12):
            bit = ask(t,mid)
            if type(bit) is not bool:
                raise TypeError("expected one comparison bit")
            width /= 2
            mid += width if bit else -width
        data.append(mid-2*sine(t))
    return tuple(dot(row,data) for row in inverse)
