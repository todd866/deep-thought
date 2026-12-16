"""Regular finite pulse menus for the additive phase register.

Each correction acts on the error word Q at a deadline k updates away.
A finite sensor quantizes the predicted free error at that deadline.
"""
from fractions import Fraction as F
from math import gcd

if __package__:
    from .phase_choice import state, step
else:
    from phase_choice import state, step


def parameters(k, n):
    if type(k) is not int or type(n) is not int or k < 2 or n < 1:
        raise ValueError("width >= 2 and menu size >= 1 must be integers")
    d = gcd(k-1, n)
    r = n//d
    return r, gcd(k-1, r)


def capacity(k, n):
    r, g = parameters(k, n)
    return r**k//g


def radius(k, n):
    r, g = parameters(k, n)
    return F(1, 2*r) if g == 1 else F(1, r)


def syndrome(z):
    return sum((i+2-len(z))*v for i, v in enumerate(z))


def quantize(errors, n):
    """Encode the desired negative free error in k symbols, each in range(r)."""
    free = state(errors)
    k = len(free)
    r, g = parameters(k, n)
    for _ in range(k):
        free = step(free)
    bias = F(1, 2) if g == 1 else F(0)
    return tuple(int((-r*y+bias)//1)%r for y in free)


def correct(symbols, n):
    """Resolve the single congruence using one upward rounding."""
    z = list(symbols)
    r, g = parameters(len(z), n)
    if any(type(x) is not int or not 0 <= x < r for x in z):
        raise ValueError("invalid sensor word")
    error = syndrome(z)%g
    if error:
        j = next(i for i in range(len(z)) if (i+2-len(z)+error)%g == 0)
        z[j] = (z[j]+1)%r
    return tuple(z)


def commands(symbols, n):
    """From the finite sensor word alone, synthesize k pulses in the n-grid."""
    z = correct(symbols, n)
    k = len(z)
    m = k-1
    r, g = parameters(k, n)
    inv = pow(m//gcd(m, n), -1, r)
    delta = [(inv*v)%r for v in z]
    total = (syndrome(delta)//g * pow(m//g, -1, r//g))%(r//g)
    running = 0
    incoming = []
    for value in delta:
        incoming.append((total+running-value)%r)
        running += value
    pulses = []
    running = 0
    for value in incoming:
        pulses.append(F((value-running)%n, n))
        running += value
    return tuple(pulses)


def block(errors, n):
    return commands(quantize(errors, n), n)


def distance(word):
    return max(min(x%1, (-x)%1) for x in word)


def calibrated_symbol(x, n):
    """Nearest r-level reading of the next phase multiplied by k-1."""
    k = len(x)
    r, _ = parameters(k, n)
    return int(((k-1)*sum(x)*r+F(1, 2))//1)%r


def calibrated_pulse(k, n, symbol):
    r, _ = parameters(k, n)
    if type(symbol) is not int or not 0 <= symbol < r:
        raise ValueError("invalid calibrated symbol")
    inv = pow((k-1)//gcd(k-1, n), -1, r)
    return F((-symbol*inv)%r, n)


def tracking_pulse(x, target, n):
    """Round the next relative phase, using the known autonomous reference."""
    parameters(len(x), n)
    if len(x) != len(target):
        raise ValueError("reference width differs")
    symbol = int(((sum(x)-sum(target))*n+F(1, 2))//1)%n
    return F((-symbol)%n, n)


def alphabet_distance(x):
    m = len(x)-1
    return distance(state(m*v for v in x))/m


if __name__ == "__main__":
    for n in (3, 6, 7, 8, 9, 10, 12, 18, 27):
        print(n, capacity(4, n), radius(4, n))
