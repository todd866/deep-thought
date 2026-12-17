import io
import unittest
from contextlib import redirect_stdout
from itertools import product
from pathlib import Path

from atlas import Complex
from emit_torsion import emit
from torsion import cone, matrix, solve, suspend, verify


class TorsionTests(unittest.TestCase):
    def test_emitted_laws(self):
        out=io.StringIO()
        with redirect_stdout(out):
            emit()
        self.assertEqual(out.getvalue(),Path(__file__).with_name("Torsion.lean").read_text())

    def test_field_blind_spot(self):
        faces=cone()
        for dim in range(2,5):
            A=matrix(faces)[1]
            rhs=[0]*(len(A)-2)+[1,1]
            old=Complex.from_facets(faces)
            marks={tuple(sorted(f)) for f in faces[-2:]}
            result=old.solve(marks)
            self.assertEqual(result[0],"witness")
            self.assertTrue(result[1] and old.verify(marks,*result))
            for p,k in [(2,1),(2,2),(2,3),(3,1),(3,2),(5,1)]:
                cert=solve(A,rhs,p,k)
                bad=p==2 and k>1
                self.assertEqual(cert[0],"obstruction" if bad else "witness")
                self.assertTrue(verify(faces,rhs,p**k,cert))
                if bad:
                    self.assertTrue(all(cert[1]))
                cert[1][0]+=1
                self.assertFalse(verify(faces,rhs,p**k,cert))
            faces=suspend(faces)

    def test_each_deletion(self):
        faces=cone()
        rhs=[0]*34+[1,1]
        for i in range(len(faces)):
            F=faces[:i]+faces[i+1:]
            b=rhs[:i]+rhs[i+1:]
            cert=solve(matrix(F)[1],b)
            self.assertEqual(cert[0],"witness")
            self.assertTrue(verify(F,b,4,cert))

    def test_depth(self):
        for p,k in [(2,2),(2,3),(2,4),(3,2)]:
            faces=cone(p**k)
            A=matrix(faces)[1]
            rhs=[0]*(len(A)-1)+[p**(k-1)]
            for j in range(1,k+1):
                cert=solve(A,rhs,p,j)
                self.assertEqual(cert[0],"obstruction" if j==k else "witness")
                self.assertTrue(verify(faces,rhs,p**j,cert))

    def test_small_dense(self):
        m=4
        for a,b,c,d in product(range(m),repeat=4):
            image={((a*x+b*y)%m,(c*x+d*y)%m) for x,y in product(range(m),repeat=2)}
            for u,v in product(range(m),repeat=2):
                kind,(x,y)=solve([[a,b],[c,d]],[u,v])
                if (u,v) in image:
                    self.assertEqual(kind,"witness")
                    self.assertEqual(((a*x+b*y)%m,(c*x+d*y)%m),(u,v))
                else:
                    self.assertEqual(kind,"obstruction")
                    self.assertEqual(((x*a+y*c)%m,(x*b+y*d)%m),(0,0))
                    self.assertNotEqual((x*u+y*v)%m,0)
        for p,k in [(4,1),(0,1),(2,0)]:
            with self.assertRaises(ValueError):
                solve([[1]],[1],p,k)
