from collections import Counter
from itertools import combinations
from unittest import TestCase

from atlas import Complex
from lens import boundary,delta,record,lift
from torsion import matrix,sign,solve,verify


class Lens(TestCase):
    def test_links(self):
        for m in (2,4,8,9):
            K,_,_,_,_=record(m)
            self.assertEqual(list(map(len,K.levels)),[8+16*m,8+112*m,192*m,96*m])
            self.assertEqual(Counter(f for t in K.levels[3] for f in combinations(t,3)),
                             Counter({f:2 for f in K.levels[2]}))
            for v, in K.levels[0]:
                link=Complex.from_facets(tuple(i for i in t if i!=v) for t in K.levels[3] if v in t)
                V,E,F=link.levels
                self.assertEqual(len(V)-len(E)+len(F),2)
                self.assertEqual(Counter(e for t in F for e in combinations(t,2)),
                                 Counter({e:2 for e in E}))
                self.assertEqual(link.betti(),[1,0,1])
                for i, in V:
                    circle=Complex.from_facets(tuple(j for j in t if j!=i) for t in F if i in t)
                    self.assertEqual(circle.betti(),[1,1])
                    self.assertEqual(set(Counter(j for e in circle.levels[1] for j in e).values()),{2})

    def test_local_and_global(self):
        for p,k in [(2,2),(2,3),(3,2)]:
            m=p**k
            K,w,z,u,rhs=record(m,m//p)
            V,E,T,Q=K.levels
            self.assertEqual(set(w),set(E))
            self.assertTrue(all(delta(w,t)%m==0 for t in T))
            self.assertEqual(len(z),12*m)
            self.assertEqual(set(boundary(z).values()),{-m,m})
            self.assertEqual(sum(w[e]*c for e,c in boundary(z).items()),m)
            b=dict(zip(T,rhs))
            self.assertEqual(sum(z[t]*b[t] for t in z),m//p)
            self.assertTrue(all(delta(b,t)==0 for t in Q))
            # A local primitive on the entire closed star, over the integers.
            for v, in V:
                faces={f for t in Q if v in t for f in combinations(t,3)}
                x={e:sign((v,*e))*b[tuple(sorted((v,*e)))]
                   for f in faces for e in combinations(f,2) if v not in e}
                self.assertTrue(all(delta(x,f)==b[f] for f in faces))
            self.assertTrue(verify(T,rhs,m,("obstruction",[z.get(f,0) for f in T])))
            self.assertTrue(verify(T,rhs,m//p,("witness",[u.get(e,0) for e in E])))
            for q in (2,3,5,7,11):
                inv=0 if q==p else pow(p,-1,q)
                self.assertTrue(verify(T,rhs,q,("witness",[u.get(e,0)+inv*w[e] for e in E])))

    def test_detector(self):
        K,_,_,_,rhs=record()
        faces=K.levels[2]
        A=matrix(faces)[1]
        for p,k,kind in [(2,1,"witness"),(2,2,"obstruction"),(3,1,"witness")]:
            out=solve(A,rhs,p,k)
            self.assertEqual(out[0],kind)
            self.assertTrue(verify(faces,rhs,p**k,out))

    def test_cover(self):
        for p,k in [(2,2),(2,3),(3,2)]:
            K,w,z,u,rhs=record(p**k,p**(k-1))
            cover,x=lift(K,w,u,p)
            b=dict(zip(K.levels[2],rhs))
            for old,new in zip(K.levels,cover.levels):
                self.assertEqual(Counter(tuple(v//p for v in f) for f in new),
                                 Counter({f:p for f in old}))
            self.assertEqual(set(x),set(cover.levels[1]))
            self.assertTrue(all(delta(x,f)==b[tuple(i//p for i in f)] for f in cover.levels[2]))
            links={v:set() for v, in cover.levels[0]}
            for a,c in cover.levels[1]:
                links[a].add(c)
                links[c].add(a)
            seen={0}
            stack=[0]
            while stack:
                fresh=links[stack.pop()]-seen
                seen.update(fresh)
                stack.extend(fresh)
            self.assertEqual(seen,set(links))

    def test_lean_export(self):
        from contextlib import redirect_stdout
        from io import StringIO
        import re
        from emit_lens import emit
        K,w,z,u,rhs=record()
        expected={}
        for f,b in zip(K.levels[2],rhs):
            i,j,k=f
            expected[((j,k),(i,k),(i,j))]=b
        text=StringIO()
        with redirect_stdout(text):
            emit()
        actual={}
        for line in text.getvalue().splitlines():
            if ", by decide⟩" not in line:
                continue
            nums=list(map(int,re.findall(r"-?\d+",line)))
            self.assertEqual(len(nums),10)
            edges=[]
            for r in range(0,9,3):
                index,a,c=nums[r:r+3]
                edge=K.levels[1][index]
                self.assertEqual((a,c),(w[edge],u.get(edge,0)))
                edges.append(edge)
            self.assertNotIn(tuple(edges),actual)
            actual[tuple(edges)]=2*nums[9]+nums[2]-nums[5]+nums[8]
        self.assertEqual(actual,expected)

    def test_minimum_sheets(self):
        from lens import minimum_cover
        for m,c,want in [(4,0,1),(4,1,4),(4,2,2),(4,4,1),(8,2,4),
                          (8,4,2),(9,3,3),(12,6,2),(12,8,3),(12,-8,3),(16,2,8)]:
            d,cover,x=minimum_cover(m,c)
            self.assertEqual(d,want)
            self.assertEqual(len(x),d*(8+112*m))
            self.assertEqual(d,next(n for n in range(1,m+1) if (c*n)%m==0))
            K,w,z,u,rhs=record(m,c)
            for low,high in zip(K.levels,cover.levels):
                self.assertEqual(Counter(tuple(v//d for v in f) for f in high),
                                 Counter({f:d for f in low}))
            # The loop has a one-sheet displacement, hence connects all d lifts.
            self.assertEqual(sum(w[e]*a for e,a in boundary(z).items()),m)
            for e,v in x.items():
                a,b=tuple(i//d for i in e)
                self.assertEqual((e[0]%d+w[a,b])%d,e[1]%d)
