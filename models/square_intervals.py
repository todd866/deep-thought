"""Certify positive product intervals using rational arithmetic. Read JSON on stdin."""
from fractions import Fraction as F
import json
import sys


def number(x):
    if type(x) not in (str, int, F):
        raise ValueError("use integers or quoted rationals")
    return F(x)


def constraints(rows):
    for i, j, lo, hi in rows:
        if not all(type(k) is str and k for k in (i,j)):
            raise ValueError("expected nonempty string labels")
        lo, hi = number(lo), number(hi)
        if not 0 < lo <= hi:
            raise ValueError("expected positive ordered interval")
        yield i, j, lo, hi


def verify(rows, receipt):
    """Check either kind of receipt without trusting the search or its graph."""
    rows = list(constraints(rows))
    if set(receipt) == {"squares"}:
        values = receipt["squares"]
        if set(values) != {v for row in rows for v in row[:2]}:
            return False
        x = {k: number(v) for k,v in values.items()}
        return all(v > 0 for v in x.values()) and all(
            lo*lo <= x[i]*x[j] <= hi*hi for i,j,lo,hi in rows)
    if set(receipt) != {"upper", "lower"}:
        return False
    balance = {}
    ratio = F(1)
    for side, sign in (("upper", 1), ("lower", -1)):
        if type(receipt[side]) is not list:
            return False
        for index in receipt[side]:
            if type(index) is not int or not 0 <= index < len(rows):
                return False
            i, j, lo, hi = rows[index]
            for label in (i,j):
                balance[label] = balance.get(label, 0)+sign
            ratio *= hi if sign == 1 else 1/lo
    return not any(balance.values()) and ratio < 1


def solve(rows):
    rows = list(constraints(rows))
    labels = list(dict.fromkeys(v for row in rows for v in row[:2]))
    arcs = []
    for k, (i,j,lo,hi) in enumerate(rows):
        for u,v in ((i,j),(j,i)):
            arcs.append(((u,-1), (v,1), hi, "upper", k))
            arcs.append(((v,1), (u,-1), 1/lo, "lower", k))
    dist = {(i,s): F(1) for i in labels for s in (-1,1)}
    parent = {}
    changed = None
    for _ in range(len(dist)):
        changed = None
        for u,v,factor,side,k in arcs:
            if dist[u]*factor < dist[v]:
                dist[v] = dist[u]*factor
                parent[v] = u,side,k
                changed = v
        if changed is None:
            break
    if changed is None:
        result = {"squares": {i: str(dist[i,1]/dist[i,-1]) for i in labels}}
    else:
        for _ in range(len(dist)):
            changed = parent[changed][0]
        start = changed
        result = {"upper": [], "lower": []}
        while True:
            changed,side,k = parent[changed]
            result[side].append(k)
            if changed == start:
                break
    if not verify(rows, result):
        raise ArithmeticError("uncertified search result")
    return result


def relax(rows, error):
    error = number(error)
    if not 0 <= error < 1:
        raise ValueError("relative error must be in [0,1)")
    return [(i,j,lo*(1-error),hi*(1+error)) for i,j,lo,hi in constraints(rows)]


def threshold(rows, bits=20):
    """Bracket the first feasible uniform relative relaxation within 2^-bits."""
    if type(bits) is not int or bits < 0:
        raise ValueError("expected nonnegative integer precision")
    rows = list(constraints(rows))
    lo = F(0)
    bad = solve(rows)
    if "squares" in bad:
        return None, (lo, bad)
    # At this error the common value min(upper) fits every product.
    hi = 1-min(r[3] for r in rows)/max(r[2] for r in rows)
    good = solve(relax(rows, hi))
    if "squares" not in good:
        raise ArithmeticError("failed initial feasible bracket")
    for _ in range(bits):
        mid = (lo+hi)/2
        evidence = solve(relax(rows, mid))
        if "squares" in evidence:
            hi, good = mid, evidence
        else:
            lo, bad = mid, evidence
    return (lo, bad), (hi, good)


if __name__ == "__main__":
    print(json.dumps(solve(json.load(sys.stdin)), sort_keys=True))
