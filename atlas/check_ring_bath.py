"""Exact finite-support checks on the integer line, without periodic wrap."""
from fractions import Fraction as Q
from itertools import product


def mix(x, y, direction=1):
    keys = x.keys() | y.keys()
    a, b = {}, {}
    for i in keys | {j - direction for j in keys}:
        u = x.get(i, 0) + y.get(i, 0)
        v = x.get(i + direction, 0) - y.get(i + direction, 0)
        if u + v:
            a[i] = Q(u + v, 2)
        if u - v:
            b[i] = Q(u - v, 2)
        assert a.get(i, 0)**2 + b.get(i, 0)**2 == Q(u*u + v*v, 2)
    return a, b


def norm(x):
    return sum(v*v for v in x.values())


for direction in (-1, 1):
    x, y = {-2: 3, 0: 5}, {-2: -1, 1: 2}
    a, b = mix(x, y, direction)
    assert mix(a, b, -direction) == (x, y)
    assert norm(a) + norm(b) == norm(x) + norm(y)

for bits in product(range(2), repeat=5):
    sites = [20 + 9*j for j in range(5)]
    x = {i+h: (-1)**h for i, bit in zip(sites, bits) if bit for h in range(9)}
    for _ in range(8):
        x = mix(x, {})[1]
    initial, history = x, []
    for _ in range(8):
        x, b = mix(x, {})
        history.append(b)
    assert norm(x) + sum(map(norm, history)) == norm(initial)
    assert all(abs(v) <= Q(1, 256) for v in x.values())
    for i, bit in zip(sites, bits):
        saved = sum(b.get(i, 0) for b in history)
        assert saved + x.get(i, 0) == initial.get(i, 0) == bit
        assert abs(saved - bit) <= Q(1, 256)
        assert (saved > Q(1, 2)) == bool(bit)
    for b in reversed(history):
        x, y = mix(x, b, -1)
        assert not y
    assert x == initial
print("Both inverse directions and 32 five-bit messages passed.")
