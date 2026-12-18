"""Anytime deterministic controller for unknown iid parity noise."""
from dataclasses import dataclass, replace
from fractions import Fraction
from math import comb
from atlas.parity_envelope import exact_sign


def rank(history):
    """Lexicographic rank among words of the same weight, and class size."""
    n, w = len(history), sum(history)
    size, index = comb(n, w), 0
    for d in history:
        n -= 1
        if d:
            index += comb(n, w)
            w -= 1
    return index, size


def rate(m, samples):
    """Round a minimiser at the clipped estimate up to the 1/m grid."""
    past = m*(m-1)//2
    if not 0 <= samples <= past:
        raise ValueError("invalid count")
    if not samples:
        return Fraction(1)
    e = min(Fraction(1, 2), Fraction(4*samples, past))
    lo, hi = 0, m
    while hi-lo > 1:
        mid = (lo+hi)//2
        if exact_sign(e, Fraction(mid, m)) < 0:
            lo = mid
        else:
            hi = mid
    return Fraction(hi, m)


def queue(history, samples):
    m = len(history)+1
    r = rate(m, samples)
    u = Fraction(*rank(history))
    bits = []
    for _ in range(m//3):
        bit = int(u >= 1-r)
        bits.append(bit)
        u = (u-1+r)/r if bit else u/(1-r)
    return tuple(bits)


@dataclass(frozen=True)
class Memory:
    m: int = 1
    past: int = 0
    history: tuple = ()
    requests: int = 0
    samples: int = 0
    bits: tuple = ()

    def prepare(self):
        """Call after reading the previous output, before taking a new block."""
        if len(self.history) < self.m:
            return self
        total = self.past+self.samples
        return Memory(self.m+1, total, bits=queue(self.history, total))

    def middle(self, p, y):
        pop = (1-p)*y
        edge = (self.bits[0] if self.bits else 0) if pop else p*(1-y)
        return (replace(self, history=self.history+(p*y,),
                        requests=self.requests+pop, bits=self.bits[pop:]), edge)

    def finish(self, z):
        return replace(self, samples=self.samples+self.history[-1]*z)
