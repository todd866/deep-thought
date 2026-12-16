"""Magic square with a Bell pair and a noisy pair of unbiased labels.

t = E[(-1)^(s xor r)] is the correlation of the label bits. The cycle
directions below are planar and use the same measurements for both labels.
Only the classical sign mask depends on the local label.
"""
from collections import Counter
from itertools import product
from math import cos, pi, sin, sqrt

if __package__:
    from .square_recover import cycle_replies
else:
    from square_recover import cycle_replies


def predicted(t):
    return (3 + t + sqrt(1 + t + t*t))/6


def directions(t):
    if not 0 <= t <= 1:
        raise ValueError("use a nonnegative correlation in [0, 1]")
    alice = [(cos(i*pi/3), sin(i*pi/3)) for i in range(4)]
    bob = []
    for j in range(3):
        x, y = (t*a+b for a, b in zip(alice[j], alice[j+1]))
        norm = sqrt(x*x + y*y)
        bob.append((x/norm, y/norm))
    return alice[:3], bob


def mask(i, j):
    return int(j in (i, (i+1) % 3))


def distribution(t, i, j, *, retune=True):
    alice, bob = directions(t if retune else 1)
    corr = sum(x*y for x, y in zip(alice[i], bob[j]))
    joint = Counter()
    for s, r, a, b in product(range(2), repeat=4):
        row, col = cycle_replies(i, j, a, b)
        row = tuple(x ^ (s * mask(i, k)) for k, x in enumerate(row))
        col = tuple(x ^ (r * mask(k, j)) for k, x in enumerate(col))
        joint[row, col] += (1+(-1)**(r+s)*t)*(1+(-1)**(a+b)*corr)/16
    return joint


def score(t, *, retune=True):
    return sum(p for i, j in product(range(3), repeat=2)
               for (a, b), p in distribution(t, i, j, retune=retune).items()
               if a[j] == b[i])/9


if __name__ == "__main__":
    print("disagreement    fixed       retuned")
    for error in (0, 0.10, 0.107, 11/102, 0.11, 0.25, 0.5):
        t = 1-2*error
        print(f"{error:12.6%}  {score(t, retune=False):10.6%}  {score(t):10.6%}")
