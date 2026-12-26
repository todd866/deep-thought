"""Recognise complete catalogues of write-once event configurations."""
from itertools import combinations


def reconstruct(records, n):
    """Return a blank, independent flip masks and strict predecessor masks."""
    rows = set(records)
    if n < 1 or not rows or any(x < 0 or x >= 1<<n for x in rows):
        raise ValueError("invalid record catalogue")
    links = [[] for _ in range(n)]
    for i,j in combinations(range(n),2):
        seen = {((x>>i)&1,(x>>j)&1) for x in rows}
        if len(seen) < 3:
            return None
        if len(seen) == 3:
            (a,b), = {(0,0),(0,1),(1,0),(1,1)}-seen
            d = 1^a^b
            links[i].append((j,d))
            links[j].append((i,d))
    polar = {}
    components = []
    for root in range(n):
        if root in polar:
            continue
        polar[root] = 0
        mask = 0
        todo = [root]
        while todo:
            i = todo.pop()
            mask |= 1<<i
            for j,d in links[i]:
                if j not in polar:
                    polar[j] = polar[i]^d
                    todo.append(j)
                elif polar[j] != polar[i]^d:
                    return None
        components.append(mask)
    blank = sum(polar[i]<<i for i in range(n))
    active = {x^blank for x in rows}
    pred = [sum(1<<j for j,d in links[i]
                if all(not (x>>i&1) or (x>>j&1) for x in active)) for i in range(n)]
    # Missing any allowed one-event extension means the catalogue is incomplete.
    if 0 not in active or (1<<n)-1 not in active:
        return None
    for x in active:
        for i,need in enumerate(pred):
            if need & ~x == 0 and (x | (1<<i)) not in active:
                return None
    return blank, components, pred
