"""Radius-two mod-two Betti numbers of products of game blocks."""

if __package__:
    from .square_homology import cliques,reduce_columns
else:
    from square_homology import cliques,reduce_columns


def cells(kinds):
    """Cube counts for the product of the unit-edge forests."""
    factors = {"square":((2,1),(2,1)), "path":((4,3),), "split":((4,2),)}
    counts = [1]
    for t in kinds:
        for vertices,edges in factors[t]:
            counts = [a*vertices+b*edges for a,b in zip(counts+[0],[0]+counts,strict=True)]
    return counts


def betti(kinds):
    """Ordinary ranks H0 through H3. The empty product is a point."""
    c = cells(kinds)
    d = kinds.count("split")
    b1 = d*(c[0]//4)-2**d+1
    b3 = sum((1 if j==3 else (-1)**j)*n for j,n in enumerate(c) if j>=3)
    return 1,b1,0,b3


def direct(vs):
    """Use only distances and boundary elimination, independent of the formula."""
    ranks = []
    for size in range(2,6):
        ranks.append(len(reduce_columns(cliques(vs,2,size))))
    return tuple(sum(1 for _ in cliques(vs,2,j+1))-down-up
                 for j,(down,up) in enumerate(zip([0]+ranks,ranks)))
