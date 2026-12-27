"""Finite reversible extension of a possibly many-to-one goal update.

``build`` returns a permutation of states.  Base states ``0 .. n-1`` are
the designated starts and retain their ordinary labels.  Non-canonical
preimages are given private chains so their first ``h`` observations agree
with iteration of the original map.
"""

from dataclasses import dataclass


def _check(f, h):
    if (type(h) is not int or h < 0 or
            any(type(x) is not int or not 0 <= x < len(f) for x in f)):
        raise ValueError("f must be a finite self-map and h nonnegative")
    if not f:
        raise ValueError("the domain must be nonempty")


@dataclass(frozen=True)
class GoalHold:
    """A reversible finite extension of ``f`` through horizon ``h``."""

    f: tuple[int, ...]
    h: int
    permutation: tuple[int, ...]
    labels: tuple[int, ...]
    chains: tuple[tuple[int, ...], ...]

    @property
    def size(self):
        return len(self.permutation)

    def run(self, start, steps):
        if not 0 <= start < len(self.f) or steps < 0:
            raise ValueError("invalid start or step count")
        state = start
        return tuple(self.labels[state := self.permutation[state]] for _ in range(steps))

    def trace(self, start):
        """Return the initial label followed by the next ``h`` labels."""
        if not 0 <= start < len(self.f):
            raise ValueError("invalid start")
        return (self.labels[start],) + self.run(start, self.h)


def build(f, h, *, routing=None):
    """Build the smallest extension with ``n + h*(n-rank(f))`` states.

    By default take the first predecessor of each target. Optionally
    specify the permutation of preparations at their first return.
    Edges routed to omitted labels pass through H private states.
    """
    f = tuple(f)
    _check(f, h)
    n = len(f)
    canonical = {}
    for x, y in enumerate(f):
        canonical.setdefault(y, x)
    extras = tuple(x for x in range(n) if canonical.get(f[x]) != x)
    omitted = tuple(y for y in range(n) if y not in canonical)
    if routing is not None:
        routing = tuple(routing)
        if (any(type(y) is not int for y in routing)
                or sorted(routing) != list(range(n))
                or any(y in canonical and y != f[x] for x, y in enumerate(routing))):
            raise ValueError("invalid routing permutation")
        extras = tuple(x for x, y in enumerate(routing) if y not in canonical)
        omitted = tuple(routing[x] for x in extras)
        canonical = {y: x for x, y in enumerate(routing) if y in canonical}
    assert len(extras) == len(omitted)
    chains = []
    next_id = n
    for _ in extras:
        chains.append(tuple(range(next_id, next_id + h)))
        next_id += h
    permutation = [None] * next_id
    for y, x in canonical.items():
        permutation[x] = y
    labels = list(range(n))
    for x, chain, end in zip(extras, chains, omitted):
        previous = x
        value = x
        for state in chain:
            value = f[value]
            permutation[previous] = state
            labels.append(value)
            previous = state
        permutation[previous] = end
    if any(p is None for p in permutation) or len(set(permutation)) != next_id:
        raise AssertionError("extension did not produce a permutation")
    return GoalHold(f, h, tuple(permutation), tuple(labels), tuple(chains))


def decode_age(machine):
    """Look up (initial label, age) on trajectories from omitted starts."""
    omitted = set(range(len(machine.f))) - set(machine.f)
    result = {}
    for start in omitted:
        state = start
        for age in range(machine.h+1):
            if state in result:
                raise ValueError("distinct histories merged")
            result[state] = start, age
            state = machine.permutation[state]
    return result


def phase_goal(h):
    """Episodes 00,01,10,11 use labels 0..3. Labels 4 and 5 hold their XOR."""
    return build((4, 5, 5, 4, 4, 5), h)
