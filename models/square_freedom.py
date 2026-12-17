"""Exact geometry at the first feasible tolerance. Read product rows as JSON."""
from fractions import Fraction as F
import json
import sys

if __package__:
    from . import square_intervals as intervals, square_radius as radius
else:
    import square_intervals as intervals, square_radius as radius


def geometry(rows, proof=None):
    rows = list(intervals.constraints(rows))
    if proof is None:
        proof = radius.exact(rows)
    if not radius.verify(rows, proof):
        raise ValueError("invalid optimum receipt")
    squares = {i: F(x) for i,x in proof["squares"].items()}
    system = radius.powered(rows, proof["degree"], F(proof["ratio"]))
    adj = {(i,s): set() for i in squares for s in (-1,1)}
    active = []
    for k,(i,j,lo,hi) in enumerate(system):
        p = squares[i]*squares[j]
        for side, bound, sign in (("upper",hi,1), ("lower",lo,-1)):
            if p == bound**2:
                adj[i,-sign].add((j,sign))
                adj[j,-sign].add((i,sign))
                active.append((k,side,(i,-sign),(j,sign)))

    def reach(start):
        seen, stack = {start}, [start]
        while stack:
            for node in adj[stack.pop()]:
                if node not in seen:
                    seen.add(node)
                    stack.append(node)
        return seen

    paths = {node: reach(node) for node in adj}
    forced = {"upper":[], "lower":[]}
    graph = {i:set() for i in squares}
    for k,side,u,v in active:
        if u in paths[v]:
            forced[side].append(k)
            i,j = u[0],v[0]
            graph[i].add(j)
            graph[j].add(i)

    # Reachability counts decrease strictly along arcs between components.
    inward = {i:len(paths[i,1])-len(paths[i,-1]) for i in squares}
    for k,side,u,v in active:
        delta = v[1]*inward[v[0]]-u[1]*inward[u[0]]
        if delta > 0 or (delta == 0) != (k in forced[side]):
            raise ArithmeticError("inconsistent inward direction")

    fixed, modes, seen = [], [], set()
    for root in graph:
        if root in seen:
            continue
        colors, stack, locked = {root:1}, [root], False
        while stack:
            i = stack.pop()
            for j in graph[i]:
                if j not in colors:
                    colors[j] = -colors[i]
                    stack.append(j)
                elif colors[j] == colors[i]:
                    locked = True
        seen.update(colors)
        if locked:
            fixed.extend(colors)
        else:
            modes.append(dict(sorted(colors.items())))
    return {"optimum":proof, "forced":forced, "inward":inward, "fixed":sorted(fixed),
            "modes":modes, "dimension":len(modes), "codimension":len(squares)-len(modes)}


if __name__ == "__main__":
    print(json.dumps(geometry(json.load(sys.stdin)), sort_keys=True))
