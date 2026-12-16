"""A three-tick experiment starting from the exact zero register."""
from fractions import Fraction as F
from math import gcd

if __package__:
    from .phase_sign import LIFTS
else:
    from phase_sign import LIFTS


WEIGHTS = (4, 3, 8)
PAIRS = ((0, 1), (1, 2), (2, 0))


def distance(a, b):
    return min((a-b)%1, (b-a)%1)


def trace(rule, pulses):
    state = (F(0),)*4
    out = []
    for p in pulses:
        incoming = (sum(a*x for a, x in zip(rule, state))+p)%1
        state = state[1:]+(incoming,)
        out.append(incoming)
    return tuple(out)


def centers(pulses):
    return tuple(trace(rule, pulses)[-1] for rule in LIFTS)


def design(n, delta=0, eta=0):
    """Return a guaranteed separating pulse word or None for the tick-three test."""
    if type(n) is not int or n <= 0 or min(delta, eta) < 0:
        raise ValueError("positive integer levels and nonnegative error bounds required")
    delta, eta = F(delta), F(eta)
    d = gcd(3, n)
    k = n//d
    errors = [(WEIGHTS[i]+WEIGHTS[j])*delta for i, j in PAIRS]
    gaps = [int(k*(e+2*eta))+1 for e in errors]
    if sum(gaps) > k:
        return None
    # Raise the least remaining clearance until every grid step is assigned.
    for _ in range(k-sum(gaps)):
        j = min(range(3), key=lambda i: gaps[i]-k*errors[i])
        gaps[j] += 1
    inv = pow(3//d, -1, k)
    a = (gaps[0]*inv)%k
    b = (a-gaps[2]*inv)%k
    return F(a, n), F(b, n), F(0)


def decode(reading, pulses, delta=0, eta=0):
    """List all rules consistent with the bounded reading."""
    if len(pulses) != 3 or min(delta, eta) < 0:
        raise ValueError("three pulses and nonnegative error bounds required")
    return tuple(rule for rule, y, w in zip(LIFTS, centers(pulses), WEIGHTS)
                 if distance(F(reading), y) <= w*F(delta)+F(eta))


if __name__ == "__main__":
    for n in range(1, 16):
        word = design(n)
        print(n, word, centers(word) if word else None)
