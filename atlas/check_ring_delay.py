"""Integer numerators for lifted phase differences, in full turns."""
from itertools import product


def check(offsets, horizon):
    current = offsets
    denominator = 1
    history = True
    for t in range(horizon + 1):
        history &= all(v % denominator == 0 for v in current)
        if len(offsets) % 2:
            expected = all((v - offsets[0]) % denominator == 0 for v in offsets)
            assert history == expected, (offsets, t)
        current = tuple(a+b for a, b in zip(current, current[1:]+current[:1]))
        denominator *= 2
    return history


if __name__ == "__main__":
    for m in (3, 5, 7):
        for offsets in product(range(-1, 2), repeat=m):
            check(offsets, 5)
        for horizon in (0, 1, 10, 100):
            offsets = (2**horizon,) + (0,)*(m-1)
            assert check(offsets, horizon)
            assert not check(offsets, horizon+1)
    for m in (2, 4, 28):
        assert check((1, -1)*(m//2), 100)
    print("Odd rings: 2457 profiles and 12 sharp examples. Even rings: 3 controls.")
