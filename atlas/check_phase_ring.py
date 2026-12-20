"""Enumerate reachable permutations by tracking the current shared phase."""
from itertools import combinations
from math import factorial


def counts(n):
    states = {(False, tuple(range(n)))}
    for x, y in [*combinations(range(n), 2), (0, 0)]:
        if x == y:
            chain = {p for _, p in states}
            closed = {p for b, p in states if not b}
            assert len(chain) == factorial(n)
            assert len(closed) == factorial(n) // 2
            for b, p in states:
                inversions = sum(i > j for i, j in combinations(p, 2))
                assert inversions % 2 == b
        # Same phase leaves the state unchanged. Opposite phase fires the switch.
        states |= {(not b, tuple(y if z == x else x if z == y else z for z in p))
                   for b, p in states}
    restored = {p for b, p in states if not b}
    assert restored == chain
    return len(chain), len(closed), len(restored)


if __name__ == "__main__":
    for size in range(2, 9):
        print(size, *counts(size))
