"""Two independent blocks against a single arbitrary site plus X spectators."""
from fractions import Fraction as F
from itertools import product
from math import prod

from models.square_rare import WORDS, SIGNS


def mass(t):
    return (1-F(t)**2)/2


def effects(t):
    # Coefficients of I, Z, transverse reflection, followed by output label.
    p = mass(t)
    if p:
        yield p, p, F(0), 0
    for label in SIGNS:
        yield (1-p)/2, -p/2, F(label*t,2), label


def raw(row, col, t, c):
    """Contract on matching words and their complements, keeping raw outcomes."""
    for a,v,b,xs in product(effects(1 if row else t), SIGNS,
                            effects(1 if col else t), product(SIGNS, repeat=3)):
        pa, za, ua, i = a
        pb, zb, ub, j = b
        alice = (1 if not i else i*v*(-1 if row else 1))
        bob = (1 if not j else j*prod(xs)*(1 if col else -1))
        total = F(0)
        for w in WORDS:
            z = (-1)**w[0]
            diag = (pa+za*z)*(pb+zb*z)
            flip = ua*v*(-1)**(1+w[0]+w[1])*(-1)**(1+w[2]+w[3])*ub*prod(xs)
            total += diag+c*(-1)**sum(w)*flip
        yield a,v,b,xs,alice*bob == (-1)**(row*col),total/256


def value(a,b,r,s,c):
    """Best CHSH signs, smaller transverse amplitudes listed first per side."""
    return (2*(mass(a)*(mass(r)+mass(s))+mass(b)*(mass(r)-mass(s)))
            + c*(s*(b+a)+r*(b-a)))


def bounds(c):
    c = F(c)
    if not F(19,20) <= c <= 1:
        raise ValueError("expected correlation in [0.95, 1]")
    lo,hi = F(0), F(1)
    for _ in range(64):
        t = (lo+hi)/2
        if t*(1+t) < c:
            lo = t
        else:
            hi = t
    return value(lo,1,lo,1,c), 2*mass(lo)**2+c*(1+2*hi-hi*hi)


if __name__ == '__main__':
    for c in (F(975628233247,10**12), F(975628233248,10**12), F(1)):
        low,high = bounds(c)
        print(c, float((14+low)/18), 'above' if low>2 else 'below' if high<2 else 'undecided')
    print((14+value(F(3,5),1,F(3,5),1,1))/18)
