"""Fixed-origin uniform phase grids and the m=12, N=29 benchmark."""
from fractions import Fraction as F
from functools import lru_cache
from .observer_compact import EPS, _candidate, check_sine, dot, sine
from .observer_ticks import MODEL, NOISE


def distinguishes(m,n):
    if m < 5 or n < 1:
        raise ValueError("criterion requires m >= 5 and positive tick count")
    return len({s*pow(2,j,n)%n for j in range(m+1) for s in (-1,1)}) == 2*(m+1)


def minimum(m):
    if m < 5:
        raise ValueError("need m >= 5")
    return next(n for n in range(2*m+3,9*(m+1)) if distinguishes(m,n))


PHASES = tuple(F(i,29) for i in range(1,15))
BITS = 36
TAIL = EPS/12


@lru_cache(None)
def design():
    check_sine()
    if not distinguishes(13,29):
        raise ArithmeticError("incomplete frequency basis")
    matrix = [[sine(t)*sine(t*2**j) for j in range(14)] for t in PHASES]
    inverse = _candidate(matrix)
    gain = sum(abs(x) for row in inverse for x in row)
    # Every omitted coefficient folds onto one column, possibly negated.
    # Each coordinate can therefore grow by at most the entire tail.
    defect = sum(abs(dot(row,col)-(i==j))*(F(1,4**j)+TAIL)
                 for i,row in enumerate(inverse) for j,col in enumerate(zip(*matrix)))
    bound = gain*(F(4,2**BITS)+NOISE+MODEL)+defect+2*TAIL
    if bound > EPS:
        raise ArithmeticError("folded inverse fails the error certificate")
    return inverse,bound


def recover(ask):
    inverse,_ = design()
    data = []
    for t in PHASES:
        mid,width = F(0),F(4)
        for _ in range(BITS):
            bit = ask(t,mid)
            if type(bit) is not bool:
                raise TypeError("expected one comparison bit")
            width /= 2
            mid += width if bit else -width
        data.append(mid-2*sine(t))
    return tuple(dot(row,data) for row in inverse)
