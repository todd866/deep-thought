"""Check a partial second scan against the exact zero-dial reference.

Pass a JSON array of changes from the reference SECOND scan on stdin.
Use quoted rationals or integers. A null omits that pair's measurement.
The first scan and the complete visible history are fixed as in PAIRS.md.
"""
import argparse
from dataclasses import dataclass
from fractions import Fraction as F
import json
import sys

if __package__:
    from .record_audit import _rational
else:
    from record_audit import _rational


def _path(count):
    # Each sensor equation joins two outgoing loads. Walk the resulting
    # path from the largest even vertex through 0 and 1 to the largest odd.
    return [*range(count - count % 2, -1, -2), *range(1, count+1, 2)]


@dataclass(frozen=True, slots=True)
class _Cell:
    index: int
    sign: int
    offset: F
    left: F
    right: F
    reachable_min: F
    reachable_max: F


def _close(segment, loads):
    # Work back along the feasible prefix, picking the nearest reachable
    # point. It is within the error allowance by the forward recurrence.
    x = segment[-1].reachable_min
    for cell in reversed(segment):
        x = min(cell.reachable_max, max(cell.reachable_min, x))
        loads[cell.index] = cell.sign*x + cell.offset


def audit(changes, error=0):
    """Find compatible loads or an inclusion-minimal inconsistent set of readings."""
    tolerance = _rational(error)
    if tolerance < 0:
        raise ValueError("error must be nonnegative")
    if not isinstance(changes, list) or not changes:
        raise ValueError("expected a nonempty array of second-scan differences")
    delta = [None if x is None else _rational(x) for x in changes]
    loads = [F()] * (len(delta)+1)
    segment = []
    edges = []
    for i in _path(len(delta)):
        if segment:
            prev = segment[-1]
            j, sign, offset = prev.index, prev.sign, prev.offset
            edge = (i+j)//2
            d = delta[edge]
            if d is None:
                _close(segment, loads)
                segment, edges = [], []
            else:
                edges.append(edge)
                if edge == 0:
                    sign, offset = -sign, -d-offset
                else:
                    offset += d if i < j else -d

        # Write oᵢ = sign*xᵢ + offset. Neighbouring x values must differ
        # by at most the tolerance. Bound each using 0 ≤ oᵢ ≤ 2μᵢ².
        if not segment:
            sign, offset = 1, F()
        cap = F(1, 2*4**i)
        a, b = (-offset, cap-offset) if sign == 1 else (offset-cap, offset)
        lo = max(prev.reachable_min - tolerance, a) if segment else a
        hi = min(prev.reachable_max + tolerance, b) if segment else b
        if lo > hi:
            # The earlier intervals were jointly feasible. The shortest
            # incompatible suffix therefore loses the conflict on any cut.
            for k in range(len(segment)-1, -1, -1):
                earlier = segment[k]
                distance = len(segment)-k
                gap = max(a-earlier.right, earlier.left-b) - distance*tolerance
                if gap > 0:
                    return {"status": "impossible", "pairs": edges[k:],
                            "end_cells": [earlier.index, i], "gap": str(gap),
                            "core_error_threshold": str(tolerance + gap/distance)}
            raise AssertionError("empty intersection without disjoint intervals")
        segment.append(_Cell(i, sign, offset, a, b, lo, hi))
    _close(segment, loads)
    return {"status": "possible", "outgoing": list(map(str, loads))}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--error", default="0", help="absolute error per repeated pair")
    args = parser.parse_args()
    try:
        result = audit(json.load(sys.stdin), args.error)
    except (ValueError, OSError) as exc:
        print(f"invalid scan — {exc}", file=sys.stderr)
        return 2
    json.dump(result, sys.stdout, indent=2)
    print()
    return 0 if result["status"] == "possible" else 1


if __name__ == "__main__":
    raise SystemExit(main())
