"""A constructive lower bound after a computational-basis label write.

Score is (16 + k*(sqrt(2)-1))/18, with k the number of pairs
retaining coherence in the chosen matching. This is not a search
over arbitrary quantum measurements.
"""
from collections import Counter
from itertools import product
from math import sqrt

MATCHINGS = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))


def best_matching(tag):
    return max((sum(tag[x] == tag[y] for x, y in matching), matching)
               for matching in MATCHINGS)


def score(k):
    return (16 + k * (sqrt(2) - 1)) / 18


def replies(i, j, a, b):
    row = ((a, a, 0), (a, a, 0), (1, 0, 1))[i]
    col = ((b, b, 1), (b, b ^ 1, 0), (0, 0, 1))[j]
    return row, col


def cycle_replies(i, j, a, b):
    """For a coherent pair. The six active cells form a cycle."""
    row = ((a, 0, a), (a ^ 1, a ^ 1, 0), (0, a, a))[i]
    col = ((b, b ^ 1, 0), (0, b ^ 1, b), (b ^ 1, 0, b))[j]
    return row, col


def masks():
    """Shared randomness sampled before questions. Even on every line."""
    for a, b, c, d in product(range(2), repeat=4):
        yield ((a, b, a ^ b), (c, d, c ^ d),
               (a ^ c, b ^ d, a ^ b ^ c ^ d))


def census():
    return Counter(best_matching(tag)[0] for tag in product(range(4), repeat=4))


if __name__ == "__main__":
    for k, count in sorted(census().items()):
        print(f"{count} maps, {k} coherent pairs, four-cell score {score(k):.8f}")
        print(f"  with the six-cell plan on coherent blocks: {8/9 + k*(2/3 + sqrt(3)/6 - 8/9)/2:.8f}")
