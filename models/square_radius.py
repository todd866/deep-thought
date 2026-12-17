"""Exact minimum uniform relaxation for positive product intervals."""
from fractions import Fraction as F
from math import prod
import json
import sys

if __package__:
    from . import square_intervals as audit
else:
    import square_intervals as audit


def powered(rows, k, ratio):
    return [(i,j,lo**k,ratio*hi**k) for i,j,lo,hi in rows]


def verify(rows, proof):
    """Check necessity and sufficiency without computing any paths or roots."""
    rows = list(audit.constraints(rows))
    if not isinstance(proof, dict) or set(proof) != {"degree","ratio","critical","squares"}:
        return False
    k, cycle = proof["degree"], proof["critical"]
    labels = {v for row in rows for v in row[:2]}
    if type(k) is not int or not 1 <= k <= max(len(labels),1):
        return False
    try:
        ratio = audit.number(proof["ratio"])
        if ratio == 1:
            if k != 1 or cycle is not None:
                return False
        else:
            if ratio < 1 or not isinstance(cycle, dict) or not audit.verify(rows, cycle):
                return False
            if len(cycle["upper"]) != k or len(cycle["lower"]) != k:
                return False
            if prod(rows[i][2] for i in cycle["lower"]) != ratio*prod(rows[i][3] for i in cycle["upper"]):
                return False
        return isinstance(proof["squares"], dict) and audit.verify(
            powered(rows,k,ratio), {"squares":proof["squares"]})
    except (KeyError, ValueError, TypeError, ZeroDivisionError):
        return False


def exact(rows):
    rows = list(audit.constraints(rows))
    initial = audit.solve(rows)
    if "squares" in initial:
        return dict(degree=1, ratio="1", critical=None, **initial)
    # Each arc is one upper followed by one lower, eliminating a common label.
    incident = {}
    for k,(i,j,lo,hi) in enumerate(rows):
        for u,v in ((i,j),(j,i)):
            incident.setdefault(u, []).append((v,k,lo,hi))
    arcs = {}
    for group in incident.values():
        for u,i,_,hi in group:
            for v,j,lo,_ in group:
                arc = (lo/hi, i, j)
                if (u,v) not in arcs or arc[0] > arcs[u,v][0]:
                    arcs[u,v] = arc
    ratio, degree, cycle = F(1), 1, None
    for start in incident:
        paths = {start:(F(1), (), ())}
        for length in range(1,len(incident)+1):
            nxt = {}
            for (u,v),(factor,i,j) in arcs.items():
                if u not in paths:
                    continue
                value, upper, lower = paths[u]
                candidate = value*factor
                if v not in nxt or candidate > nxt[v][0]:
                    nxt[v] = candidate, upper+(i,), lower+(j,)
            paths = nxt
            if start in paths:
                value, upper, lower = paths[start]
                if value**degree > ratio**length:
                    ratio, degree = value, length
                    cycle = {"upper":list(upper), "lower":list(lower)}
    assignment = audit.solve(powered(rows, degree, ratio))
    result = dict(degree=degree, ratio=str(ratio), critical=cycle, **assignment)
    if not verify(rows, result):
        raise ArithmeticError("uncertified optimum")
    return result


if __name__ == "__main__":
    print(json.dumps(exact(json.load(sys.stdin)), sort_keys=True))
