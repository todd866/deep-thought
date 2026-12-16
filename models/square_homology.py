"""Small independent mod-two checks on the joint-history distance filtration."""
from collections import Counter
from itertools import combinations


def cliques(vs,radius,size):
    points = sorted(vs)
    later = {v:{w for w in points if v<w and sum(i!=j for i,j in zip(v,w,strict=True))<=radius}
             for v in points}

    def extend(prefix,others):
        if len(prefix)==size:
            yield prefix
        elif len(others)+len(prefix)>=size:
            for v in others:
                yield from extend(prefix+(v,),others & later[v])
    yield from extend((),set(points))


def faces(cell):
    return combinations(cell,len(cell)-1)


def reduce_columns(cells):
    pivots = {}
    for cell in cells:
        col = set(faces(cell))
        while col:
            v = max(col)
            if v not in pivots:
                pivots[v] = col
                break
            col ^= pivots[v]
    return pivots


def check_spheres(vs,k,cubes):
    """Return ambient Betti number and rank of the selected cross-polytope cycles."""
    size = 2**(k-1)
    cells = list(cliques(vs,k-1,size))
    boundary = reduce_columns(cliques(vs,k-1,size+1))
    dimension = len(cells)-len(reduce_columns(cells))-len(boundary)
    old = len(boundary)
    for cube in cubes:
        if len(cube)!=2**k:
            raise ValueError("missing binary corner")
        chain = {c for c in cells if all(x in cube for x in c)}
        counts = Counter(f for c in chain for f in faces(c))
        if len(chain)!=2**size or set(counts.values())!={2}:
            raise ValueError("invalid sphere")
        while chain:
            v = max(chain)
            if v not in boundary:
                boundary[v] = chain
                break
            chain ^= boundary[v]
    return dimension,len(boundary)-old
