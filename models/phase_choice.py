"""Capture an exact phase lock and optionally choose its finite alphabet.

Assume zero dynamical offset. All turns and additive pulses are rational.
The section is discontinuous where a measured turn wraps around zero.
"""
from fractions import Fraction as F
from itertools import product


def state(xs):
    xs = tuple(F(x)%1 for x in xs)
    if len(xs) < 2:
        raise ValueError("need at least two phases")
    return xs


def step(x, pulse=0):
    return x[1:]+((sum(x)+pulse)%1,)


def undo(x, pulse=0):
    return ((x[-1]-sum(x[:-1])-pulse)%1,)+x[:-1]


def observe(x):
    """k closure coordinates of the free trajectory starting at x."""
    k = len(x)
    out = []
    for _ in range(k):
        out.append(((k-1)*(sum(x)-x[0]))%1)
        x = step(x)
    return tuple(out)


def section(errors):
    """One choice of preimage under observe, independent of the hidden start."""
    errors = state(errors)
    m = len(errors)-1
    offsets, running = [], F(0)
    for e in errors:
        delta = e/m
        offsets.append(running-delta)
        running += delta
    total = -sum(offsets)/m
    return state(total+b for b in offsets)


def pulses(errors, label=0):
    """The optional label is the coset of the actual start minus its section."""
    r = section(errors)
    m = len(r)-1
    if type(label) is not int or not 0 <= label < m:
        raise ValueError("invalid coset label")
    r = state(y+F(label, m*m) for y in r)
    return tuple((-sum(r[j:]))%1 for j in range(len(r)))


def probe(first_phase, k):
    """An absolute sensor with k-1 possible outputs. No access to the section."""
    if k < 2:
        raise ValueError("need at least two phases")
    m = k-1
    return int((F(first_phase)*m*m)//1) % m


def side_label(symbol, errors):
    """Correct the probe reading using only the free error record."""
    r = section(errors)
    m = len(r)-1
    if type(symbol) is not int or not 0 <= symbol < m:
        raise ValueError("invalid probe symbol")
    return (symbol-probe(r[0], len(r)))%m


def apply_pulses(x, commands):
    for p in commands:
        x = step(x, p)
    return x


def kernel(k):
    if k < 2:
        raise ValueError("need at least two phases")
    m = k-1
    for j in range(m):
        for digits in product(range(m), repeat=k):
            yield tuple(F(j+m*d, m*m) for d in digits)


if __name__ == "__main__":
    from collections import Counter
    start = state([F(i, 17) for i in range(1, 5)])
    errors = observe(start)
    command = pulses(errors)
    hits = Counter()
    for z in kernel(4):
        x = state(a+b for a, b in zip(start, z))
        for name, moves in [("blind", command),
                            ("one trit", pulses(errors, side_label(probe(x[0], 4), errors)))]:
            end = apply_pulses(x, moves)
            hits[name, "lock"] += int(not any(observe(end)))
            hits[name, "thirds"] += int(all((3*y)%1 == 0 for y in end))
    print(dict(hits))
