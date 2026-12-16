"""Exact audit of neighbour and antipodal separations on a cyclic scan.

Input is ``{"values": [integer-or-fraction, ...]}``, with an even number of
values.  Fractions are returned as JSON integers where possible, otherwise
canonical ``"p/q"`` strings.
"""
from fractions import Fraction
import json
import re
import sys

MAX_VALUES = 4096


def _fraction(value):
    if isinstance(value, bool) or not isinstance(value, (int, str)):
        raise ValueError("values must be integers or fraction strings")
    if isinstance(value, str):
        if len(value) > 256 or not re.fullmatch(r"[+-]?[0-9]+(?:/[0-9]+)?", value):
            raise ValueError("expected a bounded integer or p/q string")
    elif value.bit_length() > 850:
        raise ValueError("integer too large")
    try:
        result = Fraction(value)
    except (ValueError, ZeroDivisionError, TypeError, OverflowError) as exc:
        raise ValueError("invalid fraction") from exc
    return result


def _json_fraction(value):
    return value.numerator if value.denominator == 1 else f"{value.numerator}/{value.denominator}"


def audit(data):
    if not isinstance(data, dict) or set(data) != {"values"}:
        raise ValueError("expected exactly a values field")
    raw = data["values"]
    if not isinstance(raw, list) or len(raw) < 2 or len(raw) % 2:
        raise ValueError("values must have an even length of at least two")
    if len(raw) > MAX_VALUES:
        raise ValueError(f"at most {MAX_VALUES} values are supported")
    values = [_fraction(value) for value in raw]
    n = len(values)
    steps = [abs(values[(i + 1) % n] - values[i]) for i in range(n)]
    M = max(steps)

    pairs = [(abs(values[i + n // 2] - values[i]), (i, i + n // 2))
             for i in range(n // 2)]
    d, worst = min(pairs, key=lambda item: (item[0], item[1]))
    # The closest pair is adjacent in sorted order. The original index
    # breaks ties consistently, including duplicate readings.
    order = sorted(range(n), key=lambda i: (values[i], i))
    all_d, all_worst = min((values[j] - values[i], (min(i, j), max(i, j)))
                           for i, j in zip(order, order[1:]))
    midpoint = (values[worst[0]] + values[worst[1]]) / 2
    return {
        "status": "ok",
        "n": n,
        "M": _json_fraction(M),
        "d": _json_fraction(d),
        "midpoint": _json_fraction(midpoint),
        "d_over_2": _json_fraction(d / 2),
        "worst_pair": list(worst),
        "d_le_M": d <= M,
        "all_pair_min": _json_fraction(all_d),
        "closest_pair": list(all_worst),
    }


def main():
    try:
        result = audit(json.load(sys.stdin))
    except (ValueError, RecursionError) as exc:
        result = {"status": "malformed", "reason": str(exc)}
        code = 2
    else:
        code = 0
    json.dump(result, sys.stdout, sort_keys=True)
    print()
    return code


if __name__ == "__main__":
    raise SystemExit(main())
