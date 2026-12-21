"""Exact finite checks. Interior bits use positions 0 through gap-2."""
from collections import Counter
from itertools import product


def step(gap, state):
    a, b = state
    interior = (1 << (gap - 1)) - 1
    left = (b << 1) | 1
    right = (b >> 1) | (1 << (gap - 2))
    return b, a ^ ((left ^ right) & ~b & interior)


def cycles(gap):
    seen = set()
    counts = Counter()
    for word in product(range(3), repeat=gap - 1):
        start = tuple(sum((x == j) << i for i, x in enumerate(word)) for j in (1, 2))
        if start in seen:
            continue
        state = start
        size = 0
        while state not in seen:
            seen.add(state)
            size += 1
            state = step(gap, state)
        assert state == start
        counts[size] += 1
    assert len(seen) == 3 ** (gap - 1)
    return counts


def main():
    count = 0
    for gap in range(3, 102, 2):
        for i in range(gap - 1):
            for start in ((0, 1 << i), (1 << i, 0)):
                state = start
                expected = 2 * (gap - int(i in (0, gap - 2)))
                for t in range(1, expected + 1):
                    state = step(gap, state)
                    assert (state == start) == (t == expected), (gap, start, t)
                count += 1
    print(count, "one-bit edits")
    for gap in range(2, 13):
        c = cycles(gap)
        odd = {p: n for p, n in c.items() if p % 2}
        print(gap, sum(c.values()), odd)
        assert odd == {gap if gap % 2 else gap - 1: 1}


if __name__ == "__main__":
    main()
