"""A signed lift obstruction on L(m,1) with an explicit triangulation and chains."""
from collections import Counter
from itertools import combinations, permutations
from math import gcd

from atlas import Complex
from torsion import sign


def delta(x, face):
    return sum((-1)**j*x.get(face[:j]+face[j+1:],0) for j in range(len(face)))


def boundary(z):
    out=Counter()
    for face,c in z.items():
        for j in range(len(face)):
            out[face[:j]+face[j+1:]]+=(-1)**j*c
    return {f:c for f,c in out.items() if c}


def lens(m=4):
    """Barycentric flags of the diagonal cyclic quotient of two joined 2m-gons."""
    if m<2:
        raise ValueError("need at least a square")
    n=2*m
    def cell(vertices):
        # Vertices have colour (polygon,parity). Normalize the first colour's sheet.
        data=sorted((v//n,v%2,(v%n)//2) for v in vertices)
        base=data[0][2]
        return tuple((i,j,(s-base)%m) for i,j,s in data)

    def simplex(i,j):
        return (i,(i+1)%n,n+j,n+(j+1)%n)

    # The first polygon edge starts at 0 or 1 in each orbit.
    reps=[simplex(i,j) for i in range(2) for j in range(n)]
    cells={cell(face) for t in reps for k in range(1,5) for face in combinations(t,k)}
    ids={c:i for i,c in enumerate(sorted(cells,key=lambda c:(len(c),c)))}
    w={}
    def flag(order):
        faces=tuple(ids[cell(order[:j])] for j in range(1,len(order)+1))
        sheets=[min((v//n,v%2,(v%n)//2) for v in order[:j])[2]
                for j in range(1,len(order)+1)]
        for i,j in combinations(range(len(order)),2):
            val=(sheets[j]-sheets[i])%m
            edge=faces[i],faces[j]
            if w.setdefault(edge,val)!=val:
                raise ValueError("incompatible lifts")
        return faces

    top=[flag(s) for t in reps for s in permutations(t)]
    space=Complex.from_facets(top)
    # Oriented disk spanning the first polygon and coned to one fixed B vertex.
    z=Counter()
    for i in range(n):
        f=(i,(i+1)%n,n)
        for perm in permutations(range(3)):
            z[flag(tuple(f[j] for j in perm))]+=sign(perm)
    return space,w,dict(z)


def record(m=4,charge=2):
    space,w,z=lens(m)
    t=space.levels[2]
    u={next(e for e in space.levels[1] if e not in boundary(z)):1}
    rhs=[charge*(delta(w,f)//m)+delta(u,f) for f in t]
    return space,w,z,u,rhs


if __name__=="__main__":
    space,w,z,u,rhs=record()
    print("face counts",list(map(len,space.levels)))
    print("disk",len(z),"boundary",boundary(z))
    print("pairing",sum(z.get(t,0)*b for t,b in zip(space.levels[2],rhs)))


def lift(space,w,u,p=2,multiplier=1):
    """Unwrap the sheet coordinate modulo p, a divisor of m.
    Vertex (v,i) has code p*v+i. Return the cover and an integer primitive.
    """
    if p<1:
        raise ValueError("positive sheet count required")
    edges={}
    for (a,b),value in w.items():
        for i in range(p):
            j=(i+value)%p
            edges[p*a+i,p*b+j]=u.get((a,b),0)+multiplier*((value+i-j)//p)
    cells=[]
    for top in space.levels[3]:
        a=top[0]
        for i in range(p):
            cells.append((p*a+i,)+tuple(p*b+(i+w[a,b])%p for b in top[1:]))
    return Complex.from_facets(cells),edges


def minimum_cover(m,charge):
    """Construct the least-degree solution and verify the downstairs lower bound."""
    space,w,z,u,rhs=record(m,charge)
    g=gcd(m,charge)
    degree=m//g
    bd=boundary(z)
    if not all(v%m==0 for v in bd.values()):
        raise ValueError("disk boundary is not divisible by the winding")
    pairing=sum(z.get(t,0)*b for t,b in zip(space.levels[2],rhs))
    if pairing!=charge:
        raise ValueError("wrong charge pairing")
    cover,x=lift(space,w,u,degree,charge//g)
    b=dict(zip(space.levels[2],rhs))
    if not all(delta(x,f)==b[tuple(i//degree for i in f)] for f in cover.levels[2]):
        raise ValueError("lifted primitive failed")
    return degree,cover,x
