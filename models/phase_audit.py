"""Exact finite phase-unwrapping audit using rational difference zones.

The readings are points on R/Z.  A lift x_j must lie within ``error`` of
``reading_j + k_j`` and consecutive lifts differ by at most ``bound``.
The true first and last lifts are required to close up to an integer, and
the reported winding is the exact integer x_q - x_0. Endpoint readings may
carry independent errors.
"""
from fractions import Fraction
import json
import re
import sys

LIMIT = 20_000
INF = None


def _frac(value, name):
    if isinstance(value, bool) or not isinstance(value, (int, str)):
        raise ValueError(f"{name} must be an integer or rational string")
    if isinstance(value, str) and not re.fullmatch(r"[+-]?\d+(?:/\d+)?", value):
        raise ValueError(f"{name} must use an integer or a/b rational string")
    try:
        return Fraction(value)
    except (TypeError, ValueError, ZeroDivisionError) as exc:
        raise ValueError(f"{name} is not a rational") from exc


def _floor(x):
    return x.numerator // x.denominator


def _ceil(x):
    return -((-x.numerator) // x.denominator)


def _close(matrix):
    """Floyd-Warshall closure of x_i-x_j <= matrix[i][j]."""
    d = [row[:] for row in matrix]
    for k in range(len(d)):
        for i in range(len(d)):
            if d[i][k] is None:
                continue
            for j in range(len(d)):
                if d[k][j] is None:
                    continue
                value = d[i][k] + d[k][j]
                if d[i][j] is None or value < d[i][j]:
                    d[i][j] = value
    return None if any(d[i][i] is not None and d[i][i] < 0
                       for i in range(len(d))) else d


def _new(size):
    return [[Fraction(0) if i == j else INF for j in range(size)]
            for i in range(size)]


def _add(d, i, j, value):
    if d[i][j] is None or value < d[i][j]:
        d[i][j] = value


def _bound(d, i):
    """Return the exact interval for variable i relative to the constant."""
    z = len(d) - 1
    return -d[z][i], d[i][z]


def _project(d, keep):
    return [[d[i][j] for j in keep] for i in keep]


def _contained(a, b):
    """Whether zone a is contained in zone b (both closed DBMs)."""
    for i in range(len(a)):
        for j in range(len(a)):
            if b[i][j] is not None and (a[i][j] is None or a[i][j] > b[i][j]):
                return False
    return True


def _initial(reading, error):
    d = _new(3)
    lo, hi = reading - error, reading + error
    _add(d, 0, 2, hi)
    _add(d, 2, 0, -lo)
    _add(d, 1, 2, hi)
    _add(d, 2, 1, -lo)
    _add(d, 0, 1, Fraction(0))
    _add(d, 1, 0, Fraction(0))
    return _close(d)


def _advance(zone, reading, error, bound, k):
    """Add one wrapped reading and one bounded step, then forget the old x."""
    # old indices are x0, x_current, constant.  New index 2 is x_next.
    d = _new(4)
    for i, ii in enumerate((0, 1, 3)):
        for j, jj in enumerate((0, 1, 3)):
            d[ii][jj] = zone[i][j]
    lo, hi = reading + k - error, reading + k + error
    _add(d, 2, 3, hi)
    _add(d, 3, 2, -lo)
    _add(d, 2, 1, bound)
    _add(d, 1, 2, bound)
    closed = _close(d)
    return None if closed is None else _project(closed, (0, 2, 3))


def _witness(chain, readings, error, bound, winding):
    """Backtrack one point through the saved two-variable zones."""
    q = len(readings) - 1
    final = chain[-1]["zone"]
    lo0, hi0 = _bound(final, 0)
    loq, hiq = _bound(final, 1)
    lo = max(lo0, loq - winding)
    hi = min(hi0, hiq - winding)
    if lo > hi:
        return None
    values = [None] * (q + 1)
    values[0] = lo
    values[q] = values[0] + winding
    for j in range(q - 1, -1, -1):
        zone = chain[j]["zone"]
        low, high = _bound(zone, 1)
        # Keep the fixed x_0 relation as well as the one-step tube.
        low = max(low, values[0] - zone[0][1], values[j + 1] - bound)
        high = min(high, values[0] + zone[1][0], values[j + 1] + bound)
        if low > high:
            return None
        values[j] = low
    ks = [state["k"] for state in chain]
    for j, value in enumerate(values):
        if not (readings[j] + ks[j] - error <= value <= readings[j] + ks[j] + error):
            return None
    return values


def audit(data):
    if not isinstance(data, dict) or set(data) != {"readings", "bound", "error"}:
        raise ValueError("expected exactly readings, bound and error")
    readings = data["readings"]
    if not isinstance(readings, list) or not 2 <= len(readings) <= 129:
        raise ValueError("readings must contain 2 through 129 rational samples")
    readings = [_frac(value, "reading") for value in readings]
    bound, error = _frac(data["bound"], "bound"), _frac(data["error"], "error")
    if bound < 0 or bound > 1:
        raise ValueError("bound must lie in [0,1]")
    if error < 0 or error >= Fraction(1, 2):
        raise ValueError("error must lie in [0,1/2)")
    # Fix the first lift index to zero by translating the whole path.
    # Retain all three bounds on x_0, x_j and x_j - x_0 in each branch.
    # A zone can be dropped only if another contains it.
    initial = _initial(readings[0], error)
    states = [{"k": 0, "zone": initial, "parent": None}]
    if initial is None:
        return {"status": "impossible", "windings": [], "witnesses": {}}
    for j in range(1, len(readings)):
        next_states = []
        for state in states:
            zone = state["zone"]
            lo, hi = _bound(zone, 1)
            left = _ceil(lo - bound - readings[j] - error)
            right = _floor(hi + bound - readings[j] + error)
            for k in range(left, right + 1):
                new_zone = _advance(zone, readings[j], error, bound, k)
                if new_zone is not None:
                    next_states.append({"k": k, "zone": new_zone, "parent": state})
        # Remove exact/subsumed duplicates per current wrapped branch.
        groups = {}
        size = 0
        for state in next_states:
            k = state["k"]
            old = groups.get(k, [])
            if any(_contained(state["zone"], other["zone"]) for other in old):
                continue
            survivors = [other for other in old
                         if not _contained(other["zone"], state["zone"])]
            survivors.append(state)
            groups[k] = survivors
            size += len(survivors) - len(old)
            if size > LIMIT:
                return {"status": "resource", "windings": [], "witnesses": {},
                        "reason": f"zone limit {LIMIT} exceeded at sample {j}"}
        states = [state for group in groups.values() for state in group]
        if not states:
            return {"status": "impossible", "windings": [], "witnesses": {}}

    witnesses = {}
    for state in states:
        zone = state["zone"]
        low, high = -zone[0][1], zone[1][0]
        for winding in range(_ceil(low), _floor(high) + 1):
            if str(winding) in witnesses:
                continue
            chain = []
            cursor = state
            while cursor is not None:
                chain.append(cursor)
                cursor = cursor["parent"]
            chain.reverse()
            values = _witness(chain, readings, error, bound, winding)
            if values is None:
                raise AssertionError("closed difference bounds had no witness")
            witnesses[str(winding)] = [str(value) for value in values]
    windings = sorted(int(key) for key in witnesses)
    status = "impossible" if not windings else "unique" if len(windings) == 1 else "ambiguous"
    return {"status": status, "windings": windings, "witnesses": witnesses}


def main():
    try:
        result = audit(json.load(sys.stdin))
    except ValueError as exc:
        json.dump({"status": "invalid", "windings": [], "witnesses": {},
                   "reason": f"malformed input: {exc}"}, sys.stdout)
        print()
        return 3
    json.dump(result, sys.stdout, sort_keys=True)
    print()
    return {"unique": 0, "ambiguous": 1, "impossible": 2}.get(result["status"], 3)


if __name__ == "__main__":
    raise SystemExit(main())
