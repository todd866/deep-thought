"""Six-cycle constraints on three banks of k write-once bits."""
CYCLE = (0, 1, 3, 7, 6, 4)


def vertex(x, k):
    mask = (1<<k)-1
    return sum((((x >> (k*i)) & mask).bit_count() % 2) << i for i in range(3))


def step(a,b):
    delta = (CYCLE.index(b)-CYCLE.index(a))%6
    if delta not in (1,5):
        raise ValueError("expected neighbouring cycle vertices")
    return 1 if delta == 1 else -1


def witness(k,j):
    """Coordinates to write for j positive and k-j negative half turns."""
    if not 0 <= j <= k or k < 1:
        raise ValueError("invalid half-turn count")
    u = 0
    path = []
    for layer in range(k):
        for _ in range(3):
            v = (u+(1 if layer < j else -1))%6
            bank = (CYCLE[u]^CYCLE[v]).bit_length()-1
            path.append(k*bank+layer)
            u = v
    return path


def all_paths(k):
    """Count monotone paths by displacement using subsets, without listing schedules."""
    ways = {0:{0:1}}
    for x in range(1<<(3*k)):
        if x not in ways:
            continue
        u = vertex(x,k)
        for i in range(3*k):
            y = x | (1<<i)
            if x == y or vertex(y,k) not in CYCLE:
                continue
            d = step(u,vertex(y,k))
            row = ways.setdefault(y,{})
            for s,count in ways[x].items():
                row[s+d] = row.get(s+d,0)+count
    return ways
