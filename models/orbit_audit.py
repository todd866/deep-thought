"""Audit whole translation orbits as a two-colouring problem.

Input is JSON ``{"components": n, "orbits": [[...], ...]}``.  Each orbit
list is a complete hyperedge of component IDs, not a partial sample.  A
colouring is avoidable when every hyperedge contains both colours.  Exit
codes are 0 forced, 1 avoidable, 2 unresolved resource limit, and 3 malformed.
"""
import json
import sys

NODE_LIMIT = 250_000
MAX_COMPONENTS = 256
MAX_ORBITS = 2048


class _Budget:
    def __init__(self, limit=NODE_LIMIT):
        self.left = limit

    def spend(self):
        self.left -= 1
        if self.left < 0:
            raise _Unresolved("search node limit exceeded")


class _Unresolved(Exception):
    pass


def _validate(data):
    if not isinstance(data, dict) or set(data) != {"components", "orbits"}:
        raise ValueError("expected exactly components and orbits")
    n = data["components"]
    if isinstance(n, bool) or not isinstance(n, int) or n <= 0:
        raise ValueError("components must be a positive integer")
    if n > MAX_COMPONENTS:
        raise _Unresolved(f"component limit {MAX_COMPONENTS} exceeded")
    raw = data["orbits"]
    if not isinstance(raw, list):
        raise ValueError("orbits must be a list of nonempty lists")
    if len(raw) > MAX_ORBITS:
        raise _Unresolved(f"orbit limit {MAX_ORBITS} exceeded")
    edges = []
    for edge in raw:
        if not isinstance(edge, list) or not edge:
            raise ValueError("each orbit must be a nonempty list")
        if any(isinstance(x, bool) or not isinstance(x, int) or not 0 <= x < n
               for x in edge):
            raise ValueError("orbit component is outside the declared range")
        edges.append(tuple(sorted(set(edge))))
    return n, edges


def _graph_colour(n, edges):
    """Return a colouring for singleton/pair edges, or None if forced."""
    colour = [-1] * n
    graph = [[] for _ in range(n)]
    for edge in edges:
        if len(edge) == 1:
            return None
        a, b = edge
        graph[a].append(b)
        graph[b].append(a)
    for start in range(n):
        if colour[start] >= 0:
            continue
        colour[start] = 0
        todo = [start]
        while todo:
            x = todo.pop()
            for y in graph[x]:
                if colour[y] < 0:
                    colour[y] = 1 - colour[x]
                    todo.append(y)
                elif colour[y] == colour[x]:
                    return None
    return [0 if value < 0 else value for value in colour]


def _solve(n, edges, budget):
    if all(len(edge) <= 2 for edge in edges):
        return _graph_colour(n, edges)
    incidence = [[] for _ in range(n)]
    for index, edge in enumerate(edges):
        for vertex in edge:
            incidence[vertex].append(index)

    def search(colour):
        budget.spend()
        # Unit propagation for a not-all-equal clause with one unknown.
        while True:
            changed = False
            for edge in edges:
                assigned = [colour[v] for v in edge if colour[v] >= 0]
                unknown = [v for v in edge if colour[v] < 0]
                if not unknown:
                    if len(set(assigned)) == 1:
                        return None
                elif assigned and len(set(assigned)) == 1 and len(unknown) == 1:
                    value = 1 - assigned[0]
                    colour[unknown[0]] = value
                    changed = True
            if not changed:
                break
        if all(value >= 0 for value in colour):
            return colour
        vertex = max((v for v in range(n) if colour[v] < 0),
                     key=lambda v: len(incidence[v]))
        for value in (0, 1):
            branch = colour[:]
            branch[vertex] = value
            answer = search(branch)
            if answer is not None:
                return answer
        return None

    return search([-1] * n)


def _forced_minimal(n, edges, budget):
    """Greedily remove redundant constraints in original index order."""
    keep = list(range(len(edges)))
    position = 0
    while position < len(keep):
        candidate = keep[:position] + keep[position + 1:]
        if _solve(n, [edges[i] for i in candidate], budget) is None:
            keep = candidate
        else:
            position += 1
    return keep


def audit(data):
    try:
        n, edges = _validate(data)
        for i, edge in enumerate(edges):
            if len(edge) == 1:
                return {"status": "forced", "minimal_conflict": [i]}
        budget = _Budget()
        colouring = _solve(n, edges, budget)
        if colouring is not None:
            return {"status": "avoidable", "coloring": colouring}
        conflict = _forced_minimal(n, edges, budget)
    except _Unresolved as exc:
        return {"status": "unresolved", "reason": str(exc)}
    return {"status": "forced", "minimal_conflict": conflict}


def main():
    try:
        result = audit(json.load(sys.stdin))
    except (ValueError, RecursionError) as exc:
        result = {"status": "malformed", "reason": str(exc)}
        code = 3
    else:
        code = {"forced": 0, "avoidable": 1, "unresolved": 2}[result["status"]]
    json.dump(result, sys.stdout, sort_keys=True)
    print()
    return code


if __name__ == "__main__":
    raise SystemExit(main())
