"""Polynomial consistency audit for signed parity checks over GF(2)."""
from __future__ import annotations

from typing import Iterable, NamedTuple


class Audit(NamedTuple):
    """Outcome of one audit.

    consistent  True when some assignment satisfies every row
    subset      sorted row indices of an inclusion-minimal contradiction, else None
    word        one satisfying assignment as packed bits, free coordinates zero, else None
    rank        rank of the check masks over GF(2)
    width       one more than the largest coordinate index named by any mask
    """

    consistent: bool
    subset: tuple[int, ...] | None
    word: int | None
    rank: int
    width: int


def rows_from_checks(checks):
    """Turn the (i, j, k) -> offset triples of triangle_learning.learn into rows."""
    return [(sum(1 << v for v in tri), offset) for tri, offset in checks.items()]


def _validated(rows):
    checked = []
    for mask, sign in rows:
        if type(mask) is not int or mask < 0:
            raise ValueError('mask must be a non-negative integer')
        if type(sign) is not int or sign not in (0, 1):
            raise ValueError('sign must be 0 or 1')
        checked.append((mask, sign))
    return checked


def audit(rows: Iterable[tuple[int, int]]) -> Audit:
    """Audit rows of (mask, sign), each demanding that the parity of the mask equal sign.

    Elimination keeps for every pivot row the XOR of input rows that produced it.
    A row that reduces to the empty mask with sign 1 closes a contradiction,
    and that recorded XOR names its rows. The least one found is returned.
    """
    rows = _validated(rows)
    width = max((mask.bit_length() for mask, _ in rows), default=0)
    pivots = {}
    best = None
    for index, (mask, sign) in enumerate(rows):
        subset = 1 << index
        while mask:
            column = mask.bit_length()-1
            if column not in pivots:
                pivots[column] = mask, sign, subset
                break
            row, other, used = pivots[column]
            mask ^= row
            sign ^= other
            subset ^= used
        if not mask and sign:
            found = tuple(i for i in range(index+1) if subset >> i & 1)
            if best is None or (len(found), found) < (len(best), best):
                best = found
    if best is not None:
        return Audit(False, best, None, len(pivots), width)
    # Free coordinates stay zero, so only bits below each pivot can be set.
    word = 0
    for column in sorted(pivots):
        row, other, _ = pivots[column]
        if ((word & row).bit_count() % 2) != other:
            word |= 1 << column
    return Audit(True, None, word, len(pivots), width)
