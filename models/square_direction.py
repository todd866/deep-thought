"""Direction-sensitive readout of the reversible oscillator bank."""
from fractions import Fraction as F
from itertools import product
from math import factorial, isqrt

if __package__:
    from .square_rates import block
else:
    from square_rates import block


def law(a, b, n, drift, ticks):
    """Exact word law for one mode. Integrate one phase per visited slot."""
    if n < 1 or min(a, b) <= 0 or a+b > F(1, 2):
        raise ValueError("invalid bank size or cuts")
    shifts = [(t % n, t*F(drift) % 1) for t in ticks]
    cuts = {}
    for slot, s in shifts:
        cuts.setdefault(slot, {F(0), F(1)}).update((z-s) % 1 for z in (0, a, a+b))
    cells = []
    for boundaries in cuts.values():
        points = sorted(boundaries)
        cells.append([(x, y-x) for x,y in zip(points, points[1:])])
    out = {}
    for box in product(*cells):
        start = dict(zip(cuts, box))
        mass = F(1, 2)
        for _, width in box:
            mass *= width
        for target in (0, 1):
            word = []
            for slot, s in shifts:
                x = (start[slot][0]+s) % 1
                hit = x < a+b and int(x >= a) == target
                word.append(int(hit))
                target ^= hit
            key = tuple(word)
            out[key] = out.get(key, 0)+mass
    return out


def lower(d, shift):
    """Lower bound on the 101 probability gap for a single switch d."""
    rows = block(d, infinite=True)
    base, maximum = rows[0][0], rows[-1][0]
    if not 0 < abs(shift) < base**2/(16*maximum):
        raise ValueError("shift outside conservative small-drift regime")
    return (abs(F(shift))/2 * F(1, 2**(2*d-1)) * (base/d)**(d-1)
            * factorial(d-1) * base**2/16 / maximum**d)


def gap_interval(d, shift, bits=128):
    """Enclose the change (swapped minus original) for either drift sign."""
    lower(d, shift)
    scale = 2**bits
    lo, hi = F(0), F(0)
    for swap in (False, True):
        for q,w,z in block(d, swap, True):
            rad = q*q-4*z
            j = isqrt(int(rad*scale**2))
            c = F(shift)*w*(1 if swap else -1)/4
            lo += c*F(j+(c < 0), scale)
            hi += c*F(j+(c > 0), scale)
    return lo, hi
