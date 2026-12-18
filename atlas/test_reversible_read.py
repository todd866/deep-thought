"""Exhaustive tiny permutation machines and a reversible online comparator."""
from itertools import permutations,product
from unittest import TestCase
from atlas.dyadic_mask import mask,readings


def possible(width,n):
    # A layer is a sorted list of bitmasks of reachable mismatch counts.
    # Relabelling destinations makes the zero transition identity. The one
    # transition ranges over all permutations of predecessor labels.
    layers = {(0,)*(width-1)+(1,)}
    for _ in range(n):
        layers = {tuple(sorted(x | (y << 1) for x,y in zip(layer,perm)))
                  for layer in layers for perm in set(permutations(layer))}
    return {e for e in range(n) if any(
        all(v < (1<<(e+1)) or not (v & ((1<<(e+1))-1)) for v in layer)
        for layer in layers)}


class ReversibleRead(TestCase):
    def test_exhaustive(self):
        for n in range(1,5):
            for width in range(1,n+1):
                self.assertEqual(possible(width,n),set())
            self.assertEqual(possible(n+1,n),set(range(n)))

    def test_replay(self):
        for n in range(1,11):
            for bits in product((0,1),repeat=n):
                state = 0
                for bit in bits:
                    state = (state+bit)%(n+1)
                self.assertEqual(state,sum(bits))
                for bit in reversed(bits):
                    state = (state-bit)%(n+1)
                self.assertEqual(state,0)

    def test_masked_comparator(self):
        for s,h in [(12,3),(192,48),(3072,192)]:
            clock,active = mask(h)
            expected = [((i & -i).bit_length()-1)%2 for i in range(1,5*s//3+1)
                        if i%clock in active]
            self.assertEqual(len(expected),readings(s,h))
            for flips in (set(),{0},{0,1},set(range(len(expected)))):
                observed = [b^(i in flips) for i,b in enumerate(expected)]
                state = 0
                for x,y in zip(expected,observed):
                    state = (state+(x!=y))%(len(expected)+1)
                self.assertEqual(state,len(flips))

    def test_autonomous_comparison(self):
        from atlas.reversible_read import Observer
        from atlas.test_dyadic_record import bit
        for s in (3,12,48,192):
            detector = Observer(s)
            for p in [None,*range(3,s+1,3)]:
                phase = count = 0
                def sample(j):
                    return bit(j) if p is None else bit((j-1)%p+1)
                for i in range(detector.period):
                    b = sample(i+1) if phase in detector.target else None
                    phase,count = detector.step(phase,count,b)
                self.assertEqual(phase,0)
                self.assertEqual(count==0,p is None)
                for i in reversed(range(detector.period)):
                    b = sample(i+1) if i in detector.target else None
                    phase,count = detector.step(phase,count,b,reverse=True)
                self.assertEqual((phase,count),(0,0))
