from itertools import product
from unittest import TestCase
from atlas.merge_read import schedule,verify


def exhaustive(n,w):
    # Each state stores a bitset of reachable Hamming weights. Try all
    # deterministic input maps from these states, quotient by label changes.
    layers = {(1,):0}
    for _ in range(n):
        new = {}
        for layer,cost in layers.items():
            maps = list(product(range(w),repeat=len(layer)))
            for z,o in product(maps,repeat=2):
                extra = int(min(len(set(z)),len(set(o)))<len(layer))
                nxt = [0]*w
                for i,a in enumerate(layer):
                    nxt[z[i]] |= a
                    nxt[o[i]] |= a<<1
                key = tuple(sorted(v for v in nxt if v))
                new[key] = min(new.get(key,n+1),cost+extra)
        layers = new
    return [min((cost for layer,cost in layers.items()
                 if all(v < 1<<(e+1) or v%(1<<(e+1))==0 for v in layer)),
                default=None) for e in range(n)]


class MergeRead(TestCase):
    def test_all_small_machines(self):
        for w,n in [(2,5),(3,4)]:
            for e,answer in enumerate(exhaustive(n,w)):
                if answer is None:
                    with self.assertRaises(ValueError):
                        list(schedule(n,e,w))
                else:
                    self.assertEqual(sum(m for _,_,m in schedule(n,e,w)),answer)

    def test_all_words(self):
        for n in range(1,9):
            for e in range(n):
                for w in range(1+min(e+1,n-e),n+2):
                    for bits in product((0,1),repeat=n):
                        self.assertEqual(verify(bits,n,e,w)[0],sum(bits)<=e)

    def test_exact_formula(self):
        for w in (2,3,8,16,64,256,1780):
            for n in (1,9,1779):
                self.assertEqual(sum(m for _,_,m in schedule(n,0,w)),(n-1)//(w-1))
