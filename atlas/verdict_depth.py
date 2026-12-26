"""Stream finite intervention suites for recorders with a known state bound."""

from itertools import combinations, product
from math import comb

from atlas.first_verdict import Recorder


def _validate(budgets, depth):
    if not budgets or None in budgets or any(type(k) is not int or k < 1
                                              for k in budgets.values()):
        raise ValueError("need a nonempty alphabet with positive integer budgets")
    if type(depth) is not int or depth < 0:
        raise ValueError("depth must be a nonnegative integer")


def trial_count(budgets, depth):
    """For h gaps after the first answer, the other depth-h must be initial silences."""
    _validate(budgets, depth)
    return sum(comb(k - 1 + h, h) * len(budgets)**h
               for k in budgets.values() for h in range(depth + 1))


def trials(budgets, depth):
    """Inspect every prefix of each maximal word, including the initial display."""
    _validate(budgets, depth)
    for a, k in budgets.items():
        different = (None, *(x for x in budgets if x != a))
        for h in range(depth + 1):
            lead = depth - h
            expected = (None,) * (lead + 1) + (a,) * (k + h)
            for places in combinations(range(lead + 1, k + depth), h):
                for letters in product(different, repeat=h):
                    word = [None] * lead + [a] * (k + h)
                    for p, letter in zip(places, letters):
                        word[p] = letter
                    yield tuple(word), expected


def first_error(reader, budgets, depth):
    """A failed prefix can be reported without executing the rest of its trial."""
    for word, expected in trials(budgets, depth):
        for n, (actual, want) in enumerate(zip(reader.run(word), expected, strict=True)):
            if actual != want:
                return word[:n]
    return None


def certify(reader, budgets, spare):
    """Apply the sharp depth theorem only within its stated capacity bound."""
    _validate(budgets, spare)
    if set(reader.tables) != {None, *budgets}:
        raise ValueError("recorder and test alphabets must agree")
    if len(reader.labels) > 1 + sum(budgets.values()) + spare:
        raise ValueError("state count exceeds the claimed upper bound")
    return first_error(reader, budgets, spare + 1) is None


def delayed_failure(k, spare):
    """Matches the two overlapping cycles in VerdictDepth.lean."""
    _validate({False: k, True: k}, spare)
    size = 2*k + 1 + spare
    labels = (None,) + (False,)*(k-1) + (True,)*k + (False,)*(1+spare)
    tables = {None: tuple(range(size))}
    for c, cycle in [(False, (*range(k), 2*k)), (True, (0, *range(k, size)))]:
        perm = list(range(size))
        for x, y in zip(cycle, cycle[1:] + cycle[:1]):
            perm[x] = y
        tables[c] = tuple(perm)
    return Recorder(labels, tables)
