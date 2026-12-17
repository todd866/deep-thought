"""Signed top-degree constraints on a triangulated cone of a circle covering."""
from collections import Counter
from itertools import combinations
from math import isqrt

from atlas import Complex


def cone(degree=4):
    """Fold a triangulated disk rim around a three-edge circle degree times."""
    if degree < 1:
        raise ValueError("positive degree required")
    n = degree * 3
    apex = 3 + n
    triangles = []
    for i in range(n):
        j = (i+1) % n
        u,v,a,b = i%3,j%3,i+3,j+3
        triangles.extend([(u,v,b),(u,b,a),(a,b,apex)])
    return triangles


def suspend(faces):
    """Opposite cone orientations cancel the equator."""
    apex = max(map(max,faces))+1
    return [f+(apex,) for f in faces]+[(f[1],f[0],*f[2:],apex+1) for f in faces]


def sign(face):
    return (-1)**sum(a>b for a,b in combinations(face,2))


def matrix(faces):
    """Oriented rows, with the columns in canonical increasing vertex order."""
    space = Complex.from_facets(faces)
    if len(faces)!=len(space.levels[-1]):
        raise ValueError("duplicate facet")
    cols = space.levels[-2]
    index = {s:i for i,s in enumerate(cols)}
    rows = []
    for f in faces:
        row = [0]*len(cols)
        for j in range(len(f)):
            t = f[:j]+f[j+1:]
            row[index[tuple(sorted(t))]] = (-1)**j * sign(t)
        rows.append(row)
    return cols,rows


def solve(rows, rhs, p=2, depth=2):
    """Solve Ax=b mod p^depth or return z with zA=0 and zb nonzero."""
    if p<2 or depth<1 or any(p%i==0 for i in range(2,isqrt(p)+1)):
        raise ValueError("expected prime and positive depth")
    m=p**depth
    n=len(rows)
    if not n or len(rhs)!=n or any(len(r)!=len(rows[0]) for r in rows):
        raise ValueError("expected nonempty rectangular system")
    width=len(rows[0])
    active=[([x%m for x in row], b%m, {i:1}) for i,(row,b) in enumerate(zip(rows,rhs))]
    pivots=[]
    while active:
        # A smallest valuation pivot divides every entry in the remaining block.
        d=1
        while d<m:
            pivot=next(((i,j) for i,(r,_,_) in enumerate(active)
                        for j,x in enumerate(r) if x%(d*p)),None)
            if pivot is not None:
                break
            d*=p
        for _,b,z in active:
            if b%d:
                return "obstruction",[(m//d)*z.get(i,0)%m for i in range(n)]
        if d==m:
            break
        i,j=pivot
        r,b,z=active.pop(i)
        inv=pow(r[j]//d,-1,m)
        r=[x*inv%m for x in r]
        b=b*inv%m
        z={k:v*inv%m for k,v in z.items()}
        pivots.append((j,d,r,b))
        for i,(s,c,w) in enumerate(active):
            if not s[j]:
                continue
            q=s[j]//d
            for k,v in z.items():
                w[k]=(w.get(k,0)-q*v)%m
            active[i]=([(x-q*y)%m for x,y in zip(s,r)],(c-q*b)%m,w)
    x=[0]*width
    for j,d,r,b in reversed(pivots):
        x[j]=((b-sum(a*t for a,t in zip(r,x)))%m)//d
    return "witness",x


def verify(faces,rhs,m,result):
    """Replay directly on oriented faces, independent of matrix elimination."""
    kind,values=result
    if len(faces)!=len(rhs) or m<2:
        return False
    cols=sorted({tuple(sorted(t)) for f in faces for t in combinations(f,len(f)-1)})
    if kind=="witness" and len(values)==len(cols):
        x=dict(zip(cols,values))
        for f,b in zip(faces,rhs):
            g=sorted(f)
            if (sum((-1)**j*x[tuple(g[:j]+g[j+1:])] for j in range(len(g)))-sign(f)*b)%m:
                return False
        return True
    if kind!="obstruction" or len(values)!=len(faces):
        return False
    z=Counter()
    for f,v in zip(faces,values):
        g=sorted(f)
        for j in range(len(g)):
            z[tuple(g[:j]+g[j+1:])]+=(-1)**j*v*sign(f)
    return all(c%m==0 for c in z.values()) and sum(v*b for v,b in zip(values,rhs))%m!=0


if __name__=="__main__":
    faces=cone()
    for dim in range(2,5):
        _,A=matrix(faces)
        rhs=[0]*(len(A)-2)+[1,1]
        for p,k in [(2,1),(2,2),(3,1),(5,1)]:
            out=solve(A,rhs,p,k)
            assert verify(faces,rhs,p**k,out)
            print(dim,len(A),p**k,out[0],sum(bool(x) for x in out[1]))
        faces=suspend(faces)
