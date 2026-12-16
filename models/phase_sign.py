"""Signed counts and common alphabet tests for ternary additive registers."""
from itertools import product
from math import prod

SUM = (1, 1, 1, 1)
LIFTS = (SUM, (1, 1, -2, 1), (1, 1, 1, -2))


def stream(rule, seed, q, length=9):
    if len(rule) != len(seed) or not seed or q < 1:
        raise ValueError("need matching nonempty rule and seed, positive modulus")
    v = list(seed)
    for _ in range(length):
        v.append(sum(a*b for a, b in zip(rule, v[-len(rule):])) % q)
    return tuple(v[len(rule):])


def words(rule):
    return tuple(stream(rule, x, 3) for x in product(range(3), repeat=4))


def signs(refs):
    return tuple(sum(prod(w[:i]+w[i+1:]) for w in refs) % 3 for i in range(9))


def masks(refs):
    return [[sum(1 << j for j, w in enumerate(refs) if w[i] == a)
             for a in range(3)] for i in range(9)]


def cover(forbidden, table):
    """None for full agreement. Otherwise return all successful single waivers."""
    if len(forbidden) != 9:
        raise ValueError("nine constraints required")
    live = 2**81-1
    waived = []
    for a, row in zip(forbidden, table):
        missed = 0 if a is None else row[a]
        waived = [w & ~missed for w in waived]+[live]
        live &= ~missed
    if live:
        return None
    return tuple(j+1 for j, w in enumerate(waived) if w)


def classify(rule):
    if len(rule) != 4 or rule[0]%3 == 0:
        raise ValueError("need a reversible ternary four-register")
    refs = words(rule)
    table = masks(refs)
    failures = [s for tail in product(range(3), repeat=5)
                if (s := cover((0,)*4+tail, table)) is not None]
    zeros = {i+1 for i, c in enumerate(signs(refs)) if c == 0}
    exceptional = {i for i in range(1, 10) if any(i not in s for s in failures)}
    return zeros, exceptional, len(failures), sum(len(s) == 9 for s in failures)


def physical(rule, start=(0, 0, 2, 6), q=7):
    """Scaled initial state start/q, scaled tolerance 1/3, coprime menu."""
    incoming = stream(rule, start, q)
    forbidden = tuple((j+2)%3 if r else None for j, r in
                      (divmod(3*v, q) for v in incoming))
    return incoming, cover(forbidden, masks(words(rule)))


if __name__ == "__main__":
    for rule in LIFTS:
        print(rule, signs(words(rule)), physical(rule))
    for rule in product(range(3), repeat=4):
        if rule[0] and sum(rule)%3 == 1:
            print(rule, classify(rule))
