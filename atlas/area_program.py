"""Compile permutations to two-plane walks and replay individual steps."""

from collections import deque


def programs(k):
    """Shortest programs in the fixed instruction alphabet for a small register."""
    if not 1 <= k <= 8:
        raise ValueError("exhaustive search is limited to 1 through 8")
    start = tuple(range(k))
    found = {start: ""}
    queue = deque([start])
    while queue:
        p = queue.popleft()
        for op, result in (
            ("A", tuple((j+1) % k for j in p)),
            ("B", tuple((1-j) % k if j < 2 else j for j in p)),
        ):
            if result not in found:
                found[result] = found[p]+op
                queue.append(result)
    return found


def moves(code, m):
    """Plane zero carries the private gates. Plane one bypasses them."""
    if m < 2 or any(c not in "AB." for c in code):
        raise ValueError("expected m >= 2 and instructions A, B or .")
    a = "E" + "N"*m + "W" + "S"*m
    b = "ENWNESWS"
    for op in code:
        for slot, word in (("A", a), ("B", b)):
            for c in word:
                yield int(slot != op), c


def step(state, move, m, k):
    """The register sees no absolute position, instruction or timing input."""
    x0, x1, z, j = state
    i, c = move
    x = [x0, x1]
    if c in "EW":
        x[i] = (x[i] + (1 if c == "E" else -1)) % m
    else:
        sign = 1 if c == "N" else -1
        nz = (z + sign*x[i]) % m
        trigger = nz if sign == 1 else z
        if i == 0:
            if x0 == 1 and trigger == 0:
                j = (j + sign) % k
            elif x0 == 0 and trigger == 1 and j < 2:
                j = (1-j) % k
        z = nz
    return x[0], x[1], z, j


def replay(word, m, k, j):
    """The observer also logs the exact active-plane displacement and total area."""
    state = (0, 0, 0, j)
    x, y = [0, 0], [0, 0]
    area = 0
    trace = []
    for i, c in word:
        state = step(state, (i, c), m, k)
        dx, dy = {"E": (1, 0), "W": (-1, 0), "N": (0, 1), "S": (0, -1)}[c]
        area += x[i]*dy
        x[i] += dx
        y[i] += dy
        if state[:3] != (x[0] % m, x[1] % m, area % m):
            raise AssertionError("device disagrees with unbounded integer geometry")
        trace.append((c, x[i], y[i], area, not any(x+y), state[2]))
    return state, trace


if __name__ == "__main__":
    for size in range(2, 9):
        found = programs(size)
        n = max(map(len, found.values()))
        print(size, len(found), n, n*16)
