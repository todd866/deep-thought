"""Exact grid check. Group prefixes by reachable endpoints and firing parity."""
from collections import Counter

HALF = 84  # 168 phase positions around a full turn


def count_closed(widths):
    states = Counter({(0, frozenset([0])): 1})
    for radius in widths:
        assert 0 <= radius < HALF // 2
        new = Counter()
        for (parity, ends), count in states.items():
            for switch in (0, 1):
                targets = frozenset((z + switch * HALF + delta) % (2 * HALF)
                                    for z in ends for delta in range(-radius, radius + 1))
                new[parity ^ switch, targets] += count
        states = new
    return tuple(sum(count for (p, ends), count in states.items() if p == bit and 0 in ends)
                 for bit in (0, 1))


if __name__ == "__main__":
    for widths in ([2]*28, [3]*28, [4]*28, [3]*27+[2], [0]*14+[6]*14):
        counts = count_closed(widths)
        print(sum(widths), counts)
        assert counts == (2**27, 2**27 if sum(widths) >= HALF else 0)
