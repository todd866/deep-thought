"""Private binary message streams with one parity constraint on the seed."""
from collections import Counter
from fractions import Fraction as F
from itertools import product


def seeds(n, bias=1):
    """bias=1 uses exactly n-1 fair bits. bias=0 gives independent pads."""
    if n < 1 or not 0 <= bias <= 1:
        raise ValueError("positive horizon and bias in [0,1] required")
    for key in product((0,1),repeat=n):
        mass = (1+(-1)**sum(key)*F(bias))/2**n
        if mass:
            yield key,mass


def step(row, key_bit, final, wildcard_seen, even, bias):
    """Generate transmitted bit and mass using only the prefix and seed."""
    if row == 2:
        return ((0,F(1,2)),(1,F(1,2)))
    intended = (1-row)^key_bit
    flip = F(bias)/(1+bias) if final and not wildcard_seen and even else F(0)
    return ((intended,1-flip),(1-intended,flip))


def run(rows, key, bias=1):
    """Conditional message law and per-tick loss, averaging uniform columns."""
    if not rows or len(rows)!=len(key) or any(i not in (0,1,2) for i in rows):
        raise ValueError("one key bit per legal row required")
    law = {():F(1)}
    losses = []
    seen = False
    for t,(i,k) in enumerate(zip(rows,key,strict=True)):
        opts = step(i,k,t+1==len(rows),seen,sum(key)%2==0,F(bias))
        law = {prefix+(m,):p*r for prefix,p in law.items() for m,r in opts if r}
        # Row zero has two negative signs. On the last column Bob
        # flips the decoded row. The other two columns always agree.
        losses.append(sum((r for m,r in opts if (m^k)==i),F(0))/3)
        seen |= i == 2
    return law,tuple(losses)


def audit(n,bias=1):
    """Enumerate all inputs, all positive-mass keys and all messages."""
    keys = dict(seeds(n,bias))
    losses = [F(0)]*n
    uniform = dict.fromkeys(product((0,1),repeat=n),F(1,2**n))
    for rows in product(range(3),repeat=n):
        law = Counter()
        for key,p in keys.items():
            conditional,risk = run(rows,key,bias)
            for word,v in conditional.items():
                law[word] += p*v
            for t,v in enumerate(risk):
                losses[t] += p*v/3**n
        if law != uniform:
            raise AssertionError((rows,law))
    excess = sum(max(p-F(1,2**n),0) for p in keys.values())
    return len(keys),excess,tuple(losses)
