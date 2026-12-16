"""Image ranks for inclusion of Hamming Rips complexes over F2."""
from collections import Counter

if __package__:
    from .square_homology import cliques,faces
    from .square_count import betti
else:
    from square_homology import cliques,faces
    from square_count import betti


def rank(columns):
    pivots = {}
    for col in columns:
        while col:
            i = col.bit_length()-1
            if i not in pivots:
                pivots[i] = col
                break
            col ^= pivots[i]
    return len(pivots)


def boundary(index,chains):
    return (sum(1<<index[f] for f in faces(c)) for c in chains)


def inclusion(vs,dim,a,b):
    """Return (source rank, image rank, target rank) from ambient matrices."""
    if dim<1 or a>b:
        raise ValueError("positive degree and ordered radii required")
    early = list(cliques(vs,a,dim+1))
    index = {v:i for i,v in enumerate(early)}
    for c in cliques(vs,b,dim+1):
        if c not in index:
            index[c] = len(index)
    lower = {v:i for i,v in enumerate(cliques(vs,b,dim))}
    za = len(early)-rank(boundary(lower,early))
    zb = len(index)-rank(boundary(lower,index))
    ba = rank(boundary(index,cliques(vs,a,dim+2)))
    bb = rank(boundary(index,cliques(vs,b,dim+2)))
    outside = rank(col>>len(early) for col in boundary(index,cliques(vs,b,dim+2)))
    return za-ba,za-bb+outside,zb-bb


def loop_bars(kinds):
    """Complete H1 barcode. Entries are (birth,death) -> multiplicity."""
    m,d = len(kinds),kinds.count("split")
    edges = sum({"square":4,"path":3,"split":2}[t] for t in kinds)*4**max(0,m-1)
    first = edges-4**m+2**d
    long = d*2**max(d-1,0)-2**d+1
    return +Counter({(1,2):first,(2,3):betti(kinds)[1]-long,(2,4):long})


def sphere_bars(kinds):
    """Certified subfamily, indexed by (degree,birth,death)."""
    counts = Counter({(0,0):1})
    for t in kinds:
        moves = {"square":((0,0,1),(1,1,2),(2,2,1)),
                 "path":((0,0,1),(1,1,3)),
                 "split":((0,0,1),(1,1,2),(1,2,1))}[t]
        new = Counter()
        for (k,w),n in counts.items():
            for j,h,v in moves:
                new[k+j,w+h] += n*v
        counts = new
    bars = Counter()
    for (k,w),n in counts.items():
        if k>=2:
            bars[2**(k-1)-1,w-(2 if w==2*k else 1),w] += n
    return bars
