"""Exact hidden state counts for periodic, simultaneous writes with exact release."""
from collections import Counter
from typing import NamedTuple


class Loads(NamedTuple):
    matched: int
    largest_mismatch: int

    @property
    def states(self):
        return max(self)

    @property
    def binary_cells(self):
        return (self.states-1).bit_length()


def loads(deadlines, symbols=2):
    """Sum the phase multiplicities in blocks of unchanged held coordinates."""
    if type(symbols) is not int or symbols < 2:
        raise ValueError("at least two symbols required")
    groups = Counter()
    for d in deadlines:
        if type(d) is not int or d < 1:
            raise ValueError("deadlines must be positive integers")
        groups[d] += 1
    if not groups:
        raise ValueError("at least one reader required")
    matched = mismatch = 1
    previous = 0
    options = symbols**sum(groups.values())
    for end in sorted(groups):
        span = end - previous
        matched += span * (options-1)
        if previous:
            mismatch += span * options
        options //= symbols**groups[end]
        previous = end
    return Loads(matched, mismatch)
