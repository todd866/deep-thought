"""Optimal prediction with a half-volume preparation and hidden idle ticks."""
from fractions import Fraction as F
from itertools import product
from math import comb


def weights(n, active=F(3,4)):
    return [comb(n,k)*active**k*(1-active)**(n-k) for k in range(n+1)]


def optimal(n, active=F(3,4)):
    """Exact for small n. Enumerates possible contents of the relevant cells."""
    w = weights(n,active)
    return (1+sum(abs(sum(s*v for s,v in zip(signs,w)))
                  for signs in product((-1,1),repeat=n+1))/2**(n+1))/2


def tape_step(tape, symbol, advance_idle):
    if not symbol and not advance_idle:
        return tape
    return (tape[-1], tape[0]*(symbol or 1), *tape[1:-1])


if __name__ == "__main__":
    for t in (0,1,2,4,8,12):
        print(t, float(optimal(t)))
