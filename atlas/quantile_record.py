"""Prefix-free quantile records. Cap and dyadic grid size are shared parameters."""
from bisect import bisect_left, bisect_right
from fractions import Fraction as Q
from itertools import accumulate


def _params(cap, grid):
    if cap <= 0 or not isinstance(grid, int) or grid <= 0 or grid & (grid-1):
        raise ValueError("expected positive cap and power-of-two grid")


def encode(atoms, cap, grid):
    """Encode (speed, weight) pairs as a string of binary digits."""
    _params(cap, grid)
    law = sorted((Q(v)/Q(cap), Q(p)) for v, p in atoms)
    if not law or any(v < 0 or v > 1 or p < 0 for v, p in law):
        raise ValueError("invalid support or weight")
    law = [(v, p) for v, p in law if p]
    if not law:
        raise ValueError("zero mass")
    ends = list(accumulate(p for _, p in law))
    total = ends[-1]
    out, previous = [], 0
    stack = [(Q(0), total)]
    while stack:
        a, b = stack.pop()
        low = law[bisect_right(ends, a)][0]
        high = law[bisect_left(ends, b)][0]
        if (b-a)*(high-low)*grid**2 > total:
            mid = (a+b)/2
            stack.extend([(mid, b), (a, mid)])
            out.append("1")
        else:
            level = int(((low+high)*grid+1)/2)
            out.extend(["0", "1"*(level-previous), "0"])
            previous = level
    return "".join(out)


def decode(bits, cap, grid):
    """Return an exact rational probability law, coalescing repeated levels."""
    _params(cap, grid)
    if len(bits) > 10*grid or set(bits)-set("01"):
        raise ValueError("invalid length or alphabet")
    result, stack = {}, [0]
    pos = level = 0
    while stack:
        depth = stack.pop()
        if pos >= len(bits):
            raise ValueError("truncated tree")
        pos += 1
        if bits[pos-1] == "1":
            if depth >= 2*(grid.bit_length()-1):
                raise ValueError("excessive depth")
            stack.extend([depth+1]*2)
        else:
            end = bits.find("0", pos)
            if end < 0 or level + end-pos > grid:
                raise ValueError("invalid increment")
            level += end-pos
            pos = end+1
            v = Q(cap)*level/grid
            result[v] = result.get(v, Q(0))+Q(1, 2**depth)
    if pos != len(bits):
        raise ValueError("trailing data")
    return list(result.items())
