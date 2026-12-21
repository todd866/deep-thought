"""Independent enumeration of memory fibres and minimax clock errors."""
from unittest import TestCase
from atlas.test_selector_reuse import pair


def write(s, x):
    a,b,z = s
    u,v = x
    return a*u,b*max(1,v),z+(v==0)


def estimate(s, horizon):
    _,b,z = s
    ticks = (b & -b).bit_length()-1+z
    return ((ticks+1)//2 + min(horizon,ticks))//2


class TestAge(TestCase):
    def test_exact_error(self):
        current = {(1,1,0)}
        fibres = {}
        for N in range(17):
            for s in current:
                fibres.setdefault(s,[]).append(N)
            best = max((v[-1]-v[0]+1)//2 for v in fibres.values())
            actual = max(abs(n-estimate(s,N)) for s,v in fibres.items() for n in v)
            self.assertEqual(actual,best)
            self.assertEqual(best,(N//2+1)//2)
            self.assertTrue(all(v[-1] <= 2*v[0] for v in fibres.values()))
            current = {write(s,x) for s in current for x in pair(1)}

    def test_equal_register(self):
        alphabet = pair(1)
        for j in range(101):
            s = (1,1,0)
            for i in [3]*(100-j)+[1,2]*j:
                s = write(s,alphabet[i])
            self.assertEqual(s,(3**100,4**100,0))

    def test_reverse_given_input(self):
        for x in pair(1):
            for s in [(1,1,0),(27,64,0),(15,12,4)]:
                a,b,z = write(s,x)
                u,v = x
                self.assertEqual((a//u,b//max(v,1),z-(v==0)),s)
