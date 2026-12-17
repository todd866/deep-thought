"""Adaptive conditional histograms on [0,1]^d, shared dimension and depth."""
from fractions import Fraction as Q
from itertools import product


def parity_law(d, m, mask):
    """One parity bit per spatial cell in lexicographic order."""
    if min(d, m) < 1 or not 0 <= mask < 2**(m**d):
        raise ValueError("invalid grid or mask")
    mass = Q(1, m**d * 2**(d-1))
    for j, cell in enumerate(product(range(m), repeat=d)):
        for v in product((0, 1), repeat=d):
            if sum(v) % 2 == (mask >> j) & 1:
                yield tuple(Q(4*a+1+2*b, 4*m) for a,b in zip(cell,v)), mass


def encode(law, d, depth):
    """Return binary digits and a rational upper bound on squared W2 error."""
    if d < 1 or depth < 0:
        raise ValueError("invalid dimension or depth")
    b = 2**d
    entries = [(tuple(map(Q,x)), Q(p)) for x,p in law]
    if any(len(x) != d or any(u < 0 or u > 1 for u in x) or p < 0 for x,p in entries):
        raise ValueError("invalid law")
    entries = [(x,p) for x,p in entries if p]
    if not entries:
        raise ValueError("zero mass")
    bits = []

    def visit(items, r):
        if r == 0:
            return Q(d,4)
        groups = [[] for _ in range(b)]
        for x,p in items:
            i = sum((2*u >= 1) << j for j,u in enumerate(x))
            groups[i].append((tuple(2*u-((i >> j)&1) for j,u in enumerate(x)),p))
        masses = [sum((p for _,p in g), Q(0)) for g in groups]
        total = sum(masses)
        den = b*8**r
        targets = [den*p/total for p in masses]
        counts = [int(a) for a in targets]
        order = sorted(range(b), key=lambda i: counts[i]-targets[i])
        for i in order[:den-sum(counts)]:
            counts[i] += 1
        bits.extend(format(c, f'0{d+3*r+1}b') for c in counts[:-1])
        common = [min(p/total, Q(c, den)) for p,c in zip(masses,counts)]
        return d*(1-sum(common)) + sum(common[i]*visit(groups[i],r-1)/4
                                       for i,c in enumerate(counts) if c)

    bound = visit(entries,depth)
    return ''.join(bits), bound


def decode(bits, d, depth):
    if d < 1 or depth < 0 or set(bits)-set('01'):
        raise ValueError("invalid parameters")
    pos, b, law = 0, 2**d, []

    def visit(cell, mass, r):
        nonlocal pos
        if not r:
            law.append((tuple(Q(2*j+1, 2**(depth+1)) for j in cell), mass))
            return
        den, width = b*8**r, d+3*r+1
        end = pos+(b-1)*width
        if end > len(bits):
            raise ValueError("truncated record")
        counts = [int(bits[i:i+width],2) for i in range(pos,end,width)]
        pos = end
        counts.append(den-sum(counts))
        if counts[-1] < 0:
            raise ValueError("invalid split")
        for i,c in enumerate(counts):
            if c:
                visit(tuple(2*x+((i >> j)&1) for j,x in enumerate(cell)), mass*Q(c,den), r-1)

    visit((0,)*d, Q(1), depth)
    if pos != len(bits):
        raise ValueError("trailing data")
    return law
