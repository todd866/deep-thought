"""Hard instances for adaptive recognition of collective memory."""
from fractions import Fraction as F
from math import prod


def hard_pair(d):
    if d < 2:
        raise ValueError("order at least two required")
    nodes = [F(0), F(1, 10000), F(1, 100), F(1, 10)]
    nodes.extend(F(j*j) for j in range(1, d-1))
    raw = [1/prod(x-y for y in nodes if y != x) for x in nodes]
    norm = sum(raw[::2])
    a = [(w/norm, x/(2*d**2)) for w, x in zip(raw[::2], nodes[::2])]
    b = [(-w/norm, x/(2*d**2)) for w, x in zip(raw[1::2], nodes[1::2])]
    anchor = F(1, 5)-9*sum(w*z for w, z in a)
    def mix(law):
        return [(F(9, 10)*w, z) for w, z in law]+[(F(1, 10), anchor)]
    return mix(a), mix(b)


def assay(counts, width):
    """Each count is the number of positive signs in a fresh panel."""
    if len(counts) != 192 or width < 1 or any(k < 0 or k > width for k in counts):
        raise ValueError("expected 192 valid panel counts")
    score = sum((2*k > width)-(2*k < width) for k in counts)
    return 20*score >= 7*len(counts)
