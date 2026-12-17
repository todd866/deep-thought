"""Local winding recovery and a reversible first-qualification recorder."""
from fractions import Fraction as F

from models.square_cup import pair


def wave(bits):
    """One ring. Right- and left-going messages each advance one site per tick."""
    n = len(bits)
    right = left = total = tuple(bits)
    yield total
    for tick in range(1, n//2+1):
        right = right[-1:] + right[:-1]
        left = left[1:] + left[:1]
        total = tuple(s ^ r ^ (l if 2*tick < n else 0)
                      for s,r,l in zip(total,right,left))
        yield total


def symbol(x,y):
    """0 waits, ±1 writes the crossing sign."""
    return 0 if x == 0 else 1-2*pair((2,1),x,y)


def step(state, incoming, horizon):
    """Signed age, wrapped into a permutation even on unreachable states."""
    if state == 0:
        return incoming
    if abs(state) < horizon:
        return state + (1 if state > 0 else -1)
    sign = state//horizon
    return 0 if sign == incoming else sign


def accuracy(side, tick):
    ready = max(0,tick-side//2+1)
    return 1-F(1,2*4**ready)


def masses(n):
    return [F(1,4**n)] + [F(3,8*4**t) for t in range(n) for _ in range(2)]


if __name__ == "__main__":
    for t in range(4,9):
        print(t, accuracy(8,t), len(masses(t-3)))
