"""A fixed 25-phase decoder with exact post-validation of an approximate inverse."""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial

SIZE = 25
EPS = F(1,4**12)
DRIFT = EPS/64
BITS = 34
TAIL = F(1,3*4**24)
PHASES = (F(1,4), F(3,8)) + tuple(F(1,4)+F(j,188) for j in range(1,24))
UNIT = F(1,2**56)


def _atan(q):
    return sum(F((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(16))


# Machin's identity and the alternating-series remainder.
PI = F(round((16*_atan(5)-4*_atan(239))*2**64),2**64)
PI_ERROR = F(1,2**65)+F(16,33*5**33)+F(4,33*239**33)


@lru_cache(None)
def _sine(t):
    x = 2*PI*(t-round(t))
    y = sum((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(16))
    return F(round(y*2**57),2**57)


def sine(t):
    return _sine(t%1)


def _candidate(matrix):
    # Floating-point arithmetic is used only to propose a rational matrix.
    n = len(matrix)
    rows = [list(map(float,row))+[float(i==j) for j in range(n)]
            for i,row in enumerate(matrix)]
    for i in range(n):
        k = max(range(i,n),key=lambda j:abs(rows[j][i]))
        rows[i],rows[k] = rows[k],rows[i]
        pivot = rows[i][i]
        rows[i] = [v/pivot for v in rows[i]]
        for j in range(n):
            if i != j:
                rows[j] = [v-rows[j][i]*w for v,w in zip(rows[j],rows[i])]
    return tuple(tuple(F(round(x*2**52),2**52) for x in row[n:]) for row in rows)


def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def check_sine():
    if abs(PI) >= 4 or PI_ERROR + F(4**33,factorial(33)) + UNIT/4 >= UNIT:
        raise ArithmeticError("sine error bound exceeded")


@lru_cache(None)
def design():
    check_sine()
    matrix = [[sine(t)*sine(2**j*t) for j in range(SIZE)] for t in PHASES]
    inverse = _candidate(matrix)
    gain = sum(abs(x) for row in inverse for x in row)
    defect = sum(abs(dot(row,col)-(i==j))*F(1,4**j)
                 for i,row in enumerate(inverse) for j,col in enumerate(zip(*matrix)))
    # Products of sines err by <= 3 units. Coefficient mass <= 4/3.
    margin = DRIFT + F(4,2**BITS) + TAIL + 6*UNIT
    bound = gain*margin + defect + TAIL
    if bound > EPS:
        raise ArithmeticError("inverse fails the uniform error certificate")
    return inverse,gain,defect,bound


def recover(ask):
    inverse,_,_,_ = design()
    readings = []
    for t in PHASES:
        x,radius = F(0),F(4)
        for _ in range(BITS):
            yes = ask(t,x)
            if type(yes) is not bool:
                raise TypeError("expected one comparison bit")
            radius /= 2
            x += radius if yes else -radius
        readings.append(x-2*sine(t))
    return tuple(dot(row,readings) for row in inverse)
