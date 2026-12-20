"""Find distinct valid selectors with identical full-grid output counts."""
from collections import deque


def collision(options):
    """Return two tables indexed by input, or None if counts identify every table.

    Each row lists the permitted hashable outputs for one input. Each input
    has unit weight. A cycle in the input/output incidence graph is a witness.
    """
    rows = [tuple(dict.fromkeys(row)) for row in options]
    if not all(rows):
        raise ValueError("an input has no permitted output")
    # Keep a forest. Before adding an edge, look for the unique existing
    # path between its endpoints. Tags separate input and output vertices.
    forest = {}
    for i, row in enumerate(rows):
        for label in row:
            start, end = (0, i), (1, label)
            parent = {start: None}
            queue = deque([start])
            while queue and end not in parent:
                u = queue.popleft()
                for v in forest.get(u, ()):
                    if v not in parent:
                        parent[v] = u
                        queue.append(v)
            if end in parent:
                path = [end]
                while path[-1] != start:
                    path.append(parent[path[-1]])
                left = [r[0] for r in rows]
                right = left.copy()
                for j in range(1, len(path), 2):
                    k = path[j][1]
                    left[k] = path[j-1][1]
                    right[k] = path[(j+1) % len(path)][1]
                return tuple(left), tuple(right)
            forest.setdefault(start, []).append(end)
            forest.setdefault(end, []).append(start)
    return None
