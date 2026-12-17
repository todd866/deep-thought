"""Direct rational Born counts for a simultaneous nonlinear magic-square plan."""
from fractions import Fraction as F
from itertools import product
from math import prod

SIGNS = (-1, 1)
WORDS = tuple(product(range(2), repeat=4))


def alice(row):
    # Local effect p(I+z Z_first + u YY) and spectator sign of YY.
    effects = [(F(1,2), 0, r, r) for r in SIGNS] if row == 0 else [
        (F(7,32), 1, 0, 0),
        (F(25,64), F(-7,25), F(24,25), 1),
        (F(25,64), F(-7,25), F(-24,25), -1)]
    for p,z,u,r in effects:
        for v in SIGNS:
            sign = r*v if row == 0 else (-r*v if r else 1)
            yield p,z,u,v,sign


def bob(col):
    for readings in product(SIGNS, repeat=4):
        first = readings[0]
        total = prod(readings)
        sign = total if col else (-1 if first == total == -1 else 1)
        yield readings, sign


def born(effect, readings, col, c, axis=(F(3,5),F(4,5))):
    """Contract the state on |w,w>. Only diagonal and complement terms survive."""
    p,z,u,v,_ = effect
    x,t = (0,1) if col else axis
    value = 0
    for w in WORDS:
        a_diag = p*(1+z*(-1)**w[0])/2
        b_diag = F(1+readings[0]*x*(-1)**w[0],16)
        # YY flips both bits with a minus sign on even input parity.
        a_flip = p*u*(-1)**(1+w[0]+w[1])*v*(-1)**(1+w[2]+w[3])/2
        b_flip = prod(readings)*F(t,16)
        value += a_diag*b_diag + c*(-1)**sum(w)*a_flip*b_flip
    return F(value/16)


def laws(c=1):
    if abs(c)>1:
        raise ValueError("invalid phase correlation")
    for row,col in product(range(2), repeat=2):
        law = {}
        for e in alice(row):
            for readings,b in bob(col):
                law[e,readings,b] = born(e,readings,col,F(c))
        yield row,col,law


def scores(c=1):
    return [sum(p for (e,_,b),p in law.items() if e[-1]*b == (-1)**(i*j))
            for i,j,law in laws(c)]


if __name__ == '__main__':
    cells = scores()
    print(cells, (sum(cells)+5)/9)
