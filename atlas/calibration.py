"""Small, auditable GF(2) calibration queries.

Rows are parity observations on ``width`` Boolean variables.  The solver keeps
the provenance of every reduced row, so every returned certificate can be
replayed using only XOR.  It deliberately uses Python integers rather than a
third-party linear algebra package.
"""

from __future__ import annotations

import json
import sys
from typing import Sequence

if __package__:
    from .atlas import eliminate
else:
    from atlas import eliminate


def _parity(value: int) -> int:
    return value.bit_count() & 1


def _mask(value: int, limit: int, name: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int) or value < 0 or value >= limit:
        raise ValueError(f"{name} must be an integer in [0, {limit})")
    return value


def _rhs_values(rhs: Sequence[int] | int, n: int) -> list[int]:
    if isinstance(rhs, bool):
        raise ValueError("rhs must be a row-bit sequence or an integer bitmask")
    if isinstance(rhs, int):
        if rhs < 0 or rhs >= (1 << n):
            raise ValueError("rhs bitmask has a bit outside the row list")
        return [(rhs >> i) & 1 for i in range(n)]
    if not isinstance(rhs, Sequence) or isinstance(rhs, (str, bytes)):
        raise ValueError("rhs must be an integer bitmask or a list of bits")
    values = list(rhs)
    if len(values) != n or any(not isinstance(v, (bool, int)) or v not in (0, 1)
                               for v in values):
        raise ValueError("rhs must contain one Boolean bit per row")
    return [int(v) for v in values]


def _solve(basis, free: int = 0, *, homogeneous: bool = False) -> int:
    """Each highest pivot depends only on lower bits, already assigned."""
    assignment = free
    for pivot in sorted(basis):
        mask, rhs, _ = basis[pivot]
        bit = (0 if homogeneous else rhs) ^ _parity(mask & assignment)
        assignment |= bit << pivot
    return assignment


def replay_assignment(rows: Sequence[int], rhs: Sequence[int] | int, assignment: int,
                      width: int) -> bool:
    """Check a returned assignment independently of the solver."""
    bits = _validate(rows, rhs, width, 0)
    if type(assignment) is not int or assignment < 0 or assignment >= 1 << width:
        return False
    return all(_parity(row & assignment) == bit for row, bit in zip(rows, bits))


def replay_combination(rows: Sequence[int], rhs: Sequence[int] | int,
                       combination: int, width: int) -> tuple[int, int]:
    """XOR the selected source rows and return its mask and right side."""
    bits = _validate(rows, rhs, width, 0)
    if type(combination) is not int or combination < 0 or combination >= 1 << len(rows):
        raise ValueError("combination is outside the row list")
    mask = value = 0
    for index, row in enumerate(rows):
        if combination >> index & 1:
            mask ^= row
            value ^= bits[index]
    return mask, value


def _validate(rows: Sequence[int], rhs: Sequence[int] | int, width: int, target: int) -> list[int]:
    if isinstance(width, bool) or not isinstance(width, int) or width < 0:
        raise ValueError("width must be a nonnegative integer")
    limit = 1 << width
    checked = [_mask(row, limit, "row") for row in rows]
    bits = _rhs_values(rhs, len(checked))
    _mask(target, limit, "target")
    return bits


def calibrate(rows: Sequence[int], rhs: Sequence[int] | int, target: int,
              width: int) -> dict:
    """Classify consistency and identifiability of a target parity.

    ``determined`` returns a target-row combination and one assignment.
    ``ambiguous`` returns two feasible assignments with opposite target values
    and their silent XOR.  ``inconsistent`` returns a cancelling false-law
    combination.  Counts are exact integers.
    """
    if not isinstance(rows, Sequence) or isinstance(rows, (str, bytes)):
        raise ValueError("rows must be a sequence of bitmasks")
    bits = _validate(rows, rhs, width, target)
    encoded = sum(bit << i for i, bit in enumerate(bits))
    basis, obstruction = eliminate(rows, encoded)
    rank = len(basis)
    nullity = width - rank
    common = {"rank": rank, "nullity": nullity, "compatible_count": 0}
    if obstruction:
        common.update(status="inconsistent", witness_combination=obstruction)
        return common
    assignment = _solve(basis)
    common["compatible_count"] = 1 << nullity
    residual, provenance = target, 0
    while residual:
        pivot = residual.bit_length() - 1
        if pivot not in basis:
            break
        mask, _, source = basis[pivot]
        residual ^= mask
        provenance ^= source
    if residual == 0:
        target_value = _parity(provenance & encoded)
        common.update(status="determined", value=target_value,
                      combination=provenance, assignment=assignment)
        assert replay_assignment(rows, bits, assignment, width)
        return common
    # The leading residual bit is free. Set just this free bit. All lower
    # bits stay zero and higher pivots cannot change the residual parity.
    changing = _solve(basis, 1 << (residual.bit_length()-1), homogeneous=True)
    other = assignment ^ changing
    value = _parity(assignment & target)
    assert replay_assignment(rows, bits, assignment, width)
    assert replay_assignment(rows, bits, other, width)
    common.update(status="ambiguous", values=[value, value ^ 1],
                  assignments=[assignment, other], silent_xor=changing)
    return common


def main() -> int:
    """JSON stdin/stdout interface for small pipeline checks."""
    payload = json.load(sys.stdin)
    result = calibrate(payload["rows"], payload["rhs"], payload["target"], payload["width"])
    json.dump(result, sys.stdout, sort_keys=True)
    sys.stdout.write("\n")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (KeyError, TypeError, ValueError) as error:
        raise SystemExit(f"calibration input error: {error}")
