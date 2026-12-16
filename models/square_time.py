"""Prefix maps on radius-one flag complexes. Rank computations are over F2."""

if __package__:
    from .square_product import vertices
    from .square_homology import cliques, faces
    from .square_scale import rank
else:
    from square_product import vertices
    from square_homology import cliques, faces
    from square_scale import rank


def counts(kinds):
    """Vertices, components and first Betti number at a completed boundary."""
    v,c,h = 1,1,0
    for t in kinds:
        e = {"square":4,"path":3,"split":2}[t]
        new_c = c*(2 if t=="split" else 1)
        h = 4*h+e*v-4*c+new_c
        v,c = 4*v,new_c
    return v,c,h


def transition(kinds,t):
    """Earlier rank, image rank, later rank when the last pair completes."""
    v,c,h = counts(kinds)
    a = 2 if t=="square" else 3
    earlier = a*h+(a-1)*(v-c)
    return earlier, earlier-(v-c if t=="split" else 0), counts((*kinds,t))[2]


def prefix(kinds,bits):
    """Rows with a positive-risk extension given only the messages seen."""
    if len(bits)>2*len(kinds) or any(b not in (0,1) for b in bits):
        raise ValueError("invalid binary prefix")
    n = len(bits)//2
    words = tuple(zip(bits[:2*n:2],bits[1:2*n:2],strict=True))
    vs = vertices(kinds[:n],words)
    if len(bits)%2:
        return {x+(i,) for x in vs for i in range(2 if kinds[n]=="square" else 3)}
    return vs


def cycle_basis(vs):
    """Track edge combinations while reducing the vertex boundary."""
    pivots = {}
    ids = {x:i for i,x in enumerate(sorted(vs))}
    for edge in cliques(vs,1,2):
        col = sum(1<<ids[x] for x in edge)
        chain = {edge}
        while col:
            i = col.bit_length()-1
            if i not in pivots:
                pivots[i] = col,chain
                break
            old,other = pivots[i]
            col ^= old
            chain ^= other
        if not col:
            yield chain


def project(earlier,later):
    """Compute H1 of both spaces and image of truncation later -> earlier."""
    length = len(next(iter(earlier)))
    if {x[:length] for x in later}!=earlier:
        raise ValueError("not a surjective prefix projection")
    index = {e:i for i,e in enumerate(cliques(earlier,1,2))}
    bounds = [sum(1<<index[e] for e in faces(t)) for t in cliques(earlier,1,3)]
    prior = rank(bounds)
    projected = []
    for chain in cycle_basis(later):
        col = 0
        for x,y in chain:
            edge = x[:length],y[:length]
            if edge[0]!=edge[1]:
                col ^= 1<<index[edge]
        projected.append(col)
    target = sum(1 for _ in cycle_basis(earlier))-prior
    back = {e:i for i,e in enumerate(cliques(later,1,2))}
    source = len(projected)-rank(sum(1<<back[e] for e in faces(t))
                                for t in cliques(later,1,3))
    return target,rank(bounds+projected)-prior,source
