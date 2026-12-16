"""Check a finite assembly record and bound its next reading exactly.

Input is a JSON object with rows and an optional total budget. Use integers
or quoted rational values, e.g. {"rows": [[1, 1], ["3/2", "1/2"]], "budget": 3}.
Only the reversible line in ScatterLine.lean is assumed.
"""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path
import sys


def _rational(value):
    if type(value) not in (int, str):
        raise ValueError("use integers or quoted rational numbers")
    try:
        return F(value)
    except (ZeroDivisionError, ValueError) as exc:
        raise ValueError(f"invalid rational number {value!r}") from exc


def _samples(rows):
    if not isinstance(rows, list) or not rows:
        raise ValueError("rows must be a nonempty list")
    width = None
    for k, row in enumerate(rows):
        if not isinstance(row, list) or not row:
            raise ValueError(f"row {k} must be a nonempty list")
        if width is None:
            width = len(row)
        if len(row) != width:
            raise ValueError(f"row {k} must have {width} entries")
        yield tuple(map(_rational, row))


def _sq(vector):
    return sum((x*x for x in vector), F())


def _sign(x, radius_sq):
    if x*x > radius_sq:
        return "+" if x > 0 else "-"
    if radius_sq == 0:
        return "0"
    return "?"


def _forecast(row, mean, slack):
    # For zero-sum deviations the squared length of a projected coordinate
    # direction is (d-1)/d. A ball in the ambient space would overstate it.
    d = len(row)
    centre = [mean + F(3, 5)*(x-mean) for x in row]
    radius_sq = F(16, 25)*slack
    coordinate_sq = radius_sq*F(d-1, d)
    return {
        "centre": list(map(str, centre)),
        "radius_squared": str(radius_sq),
        "coordinate_radius_squared": str(coordinate_sq),
        "signs": [_sign(x, coordinate_sq) for x in centre],
    }


def audit(rows, budget=None):
    """Return exact lower bounds, first incompatible tick and next-step support."""
    limit = None if budget is None else _rational(budget)
    if limit is not None and limit < 0:
        raise ValueError("a squared-amplitude budget must be nonnegative")
    stream = _samples(rows)
    row = next(stream)
    d = len(row)
    mean = sum(row)/d
    cost = _sq(row)
    minima = [str(cost)]
    conflict = None
    first = 0 if limit is not None and cost > limit else None
    for k, sample in enumerate(stream, 1):
        if conflict is not None:
            continue  # Finish structural validation even after a mathematical failure.
        if sum(sample) != d*mean:
            conflict = k
            if first is None:
                first = k
            continue
        # A consecutive pair forces the centred incoming cell uniquely.
        cost += _sq((5*(y-mean) - 3*(x-mean))/4 for x, y in zip(row, sample, strict=True))
        row = sample
        minima.append(str(cost))
        if first is None and limit is not None and cost > limit:
            first = k
    status = ("mean-conflict" if conflict is not None else
              "over-budget" if first is not None else "possible")
    return {
        "status": status,
        "first_failure": first,
        "mean_conflict": conflict,
        "mean": str(mean),
        "budget": None if limit is None else str(limit),
        "minimum": None if conflict is not None else str(cost),
        "prefix_minima": minima,
        "next": _forecast(row, mean, limit-cost)
                if first is None and limit is not None else None,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record", nargs="?", type=Path,
                        help="JSON file (default stdin)")
    args = parser.parse_args()
    try:
        if args.record is None or str(args.record) == "-":
            request = json.load(sys.stdin)
        else:
            with args.record.open(encoding="utf-8") as stream:
                request = json.load(stream)
        if (not isinstance(request, dict) or "rows" not in request or
                set(request) - {"rows", "budget"}):
            raise ValueError("expected an object with rows and optional budget")
        result = audit(request["rows"], request.get("budget"))
    except (ValueError, OSError) as error:
        parser.error(str(error))
    json.dump(result, sys.stdout, indent=2)
    print()
    return 0 if result["status"] == "possible" else 1


if __name__ == "__main__":
    raise SystemExit(main())
