"""Identify the three phase rules without reset or a calibrated phase origin."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd

if __package__:
    from .phase_probe import LIFTS, distance
else:
    from phase_probe import LIFTS, distance

A, B, C = LIFTS


def dot(rule, word):
    return sum(c*x for c, x in zip(rule, word, strict=True))


def resolution(n):
    if type(n) is not int or n < 1:
        raise ValueError("positive integer menu size required")
    return n//gcd(n, 3)


def command(n, readings):
    """Feedback at ticks five and six, zero otherwise."""
    k = resolution(n)
    if k == 1:
        raise ValueError("no pulse outside the ternary code")
    if len(readings) not in (4, 5):
        return F(0)
    rule = B if len(readings) == 4 else C
    base = dot(rule, readings[-4:])-readings[-1]
    return max((F(j, n) for j in range(k)), key=lambda p: distance(3*(base+p), 0))


def fixed(n):
    if resolution(n) == 1:
        raise ValueError("no pulse outside the ternary code")
    return (F(0),)*6+(F(1, n), F(1, n), F(0))


def candidates(readings, commands, eta=0, delta=0):
    """Exact at zero error. A conservative filter for bounded errors."""
    if len(readings) != len(commands) or min(eta, delta) < 0:
        raise ValueError("mismatched lengths or negative errors")
    out = []
    for rule in LIFTS:
        residuals = [(readings[t]-dot(rule, readings[t-4:t])-commands[t])%1
                     for t in range(4, len(readings))]
        radius = (1+sum(map(abs, rule)))*eta+delta
        if rule == A:
            ok = all(distance(a, b) <= 2*radius for a, b in combinations(residuals, 2))
        else:
            ok = all(distance(a, 0) <= radius for a in residuals)
        if ok:
            out.append(rule)
    return tuple(out)


def trial(rule, start, offset, n, feedback=True, sensor=None, actuator=None):
    length = 7 if feedback else 9
    if rule not in LIFTS or len(start) != 4:
        raise ValueError("expected a candidate row and four phases")
    sensor = (0,)*length if sensor is None else sensor
    actuator = (0,)*length if actuator is None else actuator
    if len(sensor) != length or len(actuator) != length:
        raise ValueError("provide one error per tick")
    x = tuple(map(F, start))
    readings, pulses = [], []
    for t in range(length):
        p = command(n, readings) if feedback else fixed(n)[t]
        x = x[1:]+((dot(rule, x)+p+actuator[t])%1,)
        readings.append((x[-1]+offset+sensor[t])%1)
        pulses.append(p)
    return tuple(readings), tuple(pulses)
