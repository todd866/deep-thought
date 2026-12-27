"""Compile equally long finite records into a smallest reversible device."""

from dataclasses import dataclass


def assignment(cost):
    """Minimum square assignment with integer dual certificate (Hungarian)."""
    n = len(cost)
    if not n or any(len(row) != n for row in cost):
        raise ValueError("expected a nonempty square cost matrix")
    # One-based indices. Column zero holds the row being inserted.
    u, v, match = ([0]*(n+1) for _ in range(3))
    for row in range(1, n+1):
        match[0] = row
        path, slack, used = [0]*(n+1), [None]*(n+1), set()
        col = 0
        while match[col]:
            used.add(col)
            i = match[col]
            best = None
            for j in range(1, n+1):
                if j in used:
                    continue
                gap = cost[i-1][j-1] - u[i] - v[j]
                if slack[j] is None or gap < slack[j]:
                    slack[j], path[j] = gap, col
                if best is None or slack[j] < best:
                    best, dest = slack[j], j
            for j in range(n+1):
                if j in used:
                    u[match[j]] += best
                    v[j] -= best
                else:
                    slack[j] -= best
            col = dest
        while col:
            match[col] = match[path[col]]
            col = path[col]
    link = [None]*n
    for j in range(1, n+1):
        link[match[j]-1] = j-1
    # Every permutation costs at least the sum of the two potentials.
    if (sorted(link) != list(range(n))
            or any(u[i+1]+v[j+1] > price for i, r in enumerate(cost)
                   for j, price in enumerate(r))
            or sum(cost[i][j] for i, j in enumerate(link)) != sum(u[1:])+sum(v[1:])):
        raise ArithmeticError("invalid assignment certificate")
    return tuple(link)


@dataclass(frozen=True)
class Machine:
    start: tuple
    step: tuple
    read: tuple
    link: tuple
    delays: tuple

    def trace(self, x, length):
        q = self.start[x]
        for _ in range(length):
            yield self.read[q]
            q = self.step[q]


def compile_rows(rows, *, clock_through=0):
    """Distinct seeds. A common decoder must recognise ages 0..clock_through."""
    rows = tuple(map(tuple, rows))
    if not rows or not rows[0] or any(len(a) != len(rows[0]) for a in rows):
        raise ValueError("nonempty records of equal length required")
    length = len(rows[0])
    if type(clock_through) is not int or not 0 <= clock_through < length:
        raise ValueError("clock must end inside the supplied record")

    def delay(a, b):
        return next(t for t in range(clock_through+1, length+1)
                    if a[t:] == b[:length-t])

    matrix = [[delay(a, b) for b in rows] for a in rows]
    link = assignment(matrix)
    delays = tuple(matrix[i][j] for i, j in enumerate(link))
    start, read = [], []
    for row, d in zip(rows, delays):
        start.append(len(read))
        read.extend(row[:d])
    step = list(range(1, len(read)+1))
    for i, j in enumerate(link):
        step[start[i]+delays[i]-1] = start[j]
    return Machine(tuple(start), tuple(step), tuple(read), link, delays)


def reset_rows(b, h, z=0):
    b = tuple(b)
    if (not b or type(h) is not int or h < 0
            or any(type(x) is not int or not 0 <= x < len(b) for x in (*b, z))):
        raise ValueError("finite self-map, blank symbol and nonnegative horizon required")
    return tuple((i,)+(z,)*h+(y,) for i, y in enumerate(b))


if __name__ == "__main__":
    for b in (tuple(range(8)), (0,)*8, (1,)*8, (1, 1, 2, 3, 4, 5, 6, 7)):
        rows = reset_rows(b, 100)
        print(b, *(len(compile_rows(rows, clock_through=k).step) for k in (0, 100)))
