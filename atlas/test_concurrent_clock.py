from itertools import permutations, product
from functools import reduce
from operator import xor
import unittest
from atlas.concurrent_clock import reconstruct


def brute(n):
    pairs = list(permutations(range(n),2))
    versions = {}
    for flags in product(range(2),repeat=len(pairs)):
        rel = {pair for pair,on in zip(pairs,flags) if on}
        if any((a,d) not in rel for a,b in rel for c,d in rel if b==c):
            continue
        ideals = [x for x in range(1<<n) if all((x>>a&1)>=(x>>b&1) for a,b in rel)]
        for blank in range(1<<n):
            rows = frozenset(x^blank for x in ideals)
            versions.setdefault(rows,{})[blank] = rel
    return versions


def compose(p,q):
    return tuple(q[i] for i in p)


class ConcurrentClock(unittest.TestCase):
    def test_every_catalogue(self):
        for n in (1,2,3):
            truth = brute(n)
            for flags in range(1,1<<(1<<n)):
                rows = frozenset(i for i in range(1<<n) if flags>>i&1)
                rec = reconstruct(rows,n)
                self.assertEqual(rec is not None, rows in truth)
                if rec is None:
                    continue
                blank, masks, pred = rec
                self.assertEqual({reduce(xor,subset,blank) for k in range(1<<len(masks))
                                  for subset in [[x for i,x in enumerate(masks) if k>>i&1]]},
                                 set(truth[rows]))
                self.assertEqual({(i,j) for i,j in permutations(range(n),2) if pred[j]>>i&1},
                                 truth[rows][blank])

    def test_chain_and_isolate(self):
        blank, comps, pred = reconstruct([0,1,3,4,5,7],3)
        self.assertEqual((blank,comps,pred),(0,[3,4],[0,1,0]))
        self.assertIsNone(reconstruct(set(range(8))-{7},3))
        self.assertIsNone(reconstruct([0,3,5,6],3))

    def test_schedules(self):
        perms = list(permutations(range(3)))
        for ops in product(perms,repeat=3):
            outcomes = {reduce(compose,(ops[i] for i in w)) for w in permutations(range(3))
                        if w.index(0)<w.index(1)}
            commute = all(compose(ops[i],ops[2])==compose(ops[2],ops[i]) for i in (0,1))
            self.assertEqual(len(outcomes)==1,commute)

    def test_reverse_components(self):
        perms = list(permutations(range(4)))
        for a,b in product(perms,repeat=2):
            if compose(a,b)!=compose(b,a):
                continue
            choices = {compose(x,y) for x in (a,tuple(map(a.index,range(4))))
                       for y in (b,tuple(map(b.index,range(4))))}
            self.assertEqual(len(choices)==1,all(compose(z,z)==perms[0] for z in (a,b)))
