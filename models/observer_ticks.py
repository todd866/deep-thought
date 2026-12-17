"""Rational triangular decoder for m=12, with a 14-bit phase clock."""
from fractions import Fraction as F
from functools import lru_cache

from .observer_compact import EPS, DRIFT, UNIT, check_sine, sine, dot

PHASES = (F(1,4),)+tuple(F(1,4)+F(1,2**(j+2)) for j in range(1,13))
TICK_ERROR = EPS/4096  # radians
SCALE = 2**36
TAIL = EPS/3
NOISE = DRIFT + F(16,3)*TICK_ERROR + F(1,2*SCALE)
MODEL = 6*UNIT


@lru_cache(None)
def design():
    check_sine()
    rows,errors,plan = [],[],[]
    for i,t in enumerate(PHASES):
        if (t*2**(i+2)).denominator != 1:
            raise ArithmeticError("later harmonics may not vanish")
        row = tuple(sine(t)*sine(t*2**j) for j in range(i+1))
        # Predict from previous coefficients; bound their errors by the
        # exact lower-triangular inverse applied to all prior margins.
        radius = F(1,4**i)+MODEL+sum(abs(x)*e for x,e in zip(row[:-1],errors,strict=True))
        b = 0
        while radius/2**b > EPS/256:
            b += 1
        inverse_row = tuple(-sum(row[k]*rows[k][j] for k in range(j,i))/row[i]
                            for j in range(i))+(1/row[i],)
        rows.append(inverse_row)
        plan.append((row,radius,b))
        errors.append(sum(abs(x)*(r/2**bits+NOISE+MODEL)
                          for x,(_,r,bits) in zip(inverse_row,plan,strict=True)))
    bound = sum(errors)+TAIL
    if bound > EPS:
        raise ArithmeticError("error certificate failed")
    return tuple(plan),bound


def recover(ask):
    coeff = []
    for t,(row,radius,b) in zip(PHASES,design()[0],strict=True):
        center = 2*sine(t)+dot(row[:-1],coeff)
        x = center
        for _ in range(b):
            yes = ask(t,F(round(x*SCALE),SCALE))
            if type(yes) is not bool:
                raise TypeError("expected comparison bit")
            radius /= 2
            x += radius if yes else -radius
        coeff.append((x-center)/row[-1])
    return tuple(coeff)
