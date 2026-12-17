from fractions import Fraction as F
import unittest

if __package__:
    from . import square_alphabet as chain, square_freedom as geom, square_intervals as audit
else:
    import square_alphabet as chain, square_freedom as geom, square_intervals as audit


class AlphabetTests(unittest.TestCase):
    def test_rotation_and_readings(self):
        rows, values = chain.window(120)
        self.assertEqual({p for _,_,p,_ in rows}, {F(1,32),F(3,32)})
        self.assertTrue(all(0 < v < 1 for v in values.values()))
        for i,j,p,_ in rows:
            product = 3*values[i]*values[j]
            if i == j:
                self.assertTrue(2*p < product < 4*p)
            else:
                self.assertEqual(product, (2 if int(i)%2 else 4)*p)
        for j in range(-120,120):
            y = chain.phase(j)
            self.assertTrue(1 < y < 3)
            self.assertEqual(chain.phase(j+1)/y, F(3,2) if y < 2 else F(1,2))

    def test_strict_tilts(self):
        for k in (1,4,25,80):
            rows, _ = chain.window(k)
            witness = chain.strict_assignment(k)
            self.assertTrue(all(2*p < 3*witness[i]*witness[j] < 4*p
                                for i,j,p,_ in rows))

    def test_finite_dimensions(self):
        for k in (1,2,5,10):
            rows, values = chain.window(k)
            expanded = audit.relax(rows,F(1,3))
            proof = dict(degree=1, ratio="1", critical=None,
                         squares={i:str(x*x) for i,x in values.items()})
            result = geom.geometry(expanded, proof)
            self.assertEqual(result["dimension"], 4*k+1)
            self.assertEqual(result["fixed"], [])
            self.assertEqual(result["forced"], {"upper":[], "lower":[]})
