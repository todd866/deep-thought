"""Cross latent phase space with the reference law under the same three-bin readout.

Offsets passed to the polygon integrator are in units of one bin, not turns.
The residue is first + last - 2*middle modulo three.
"""
from collections import Counter
from fractions import Fraction as F

if __package__:
    from .phase_direction import area, clip
else:
    from phase_direction import area, clip


def check_width(k):
    if type(k) is not int or k < 4 or k%3 != 1:
        raise ValueError("require k = 1 modulo 3 and k >= 4")


def band(poly, a, b, low):
    return clip(clip(poly, a, b, low+1), -a, -b, -low)


def square():
    return [(F(x), F(y)) for x, y in [(0, 0), (1, 0), (1, 1), (0, 1)]]


def continuous(offset=0):
    """Forward continuous register conditional on the net residual offset."""
    s = F(offset)%3
    out = Counter()
    for j in range(-1, 5):
        out[j%3] += area(band(square(), -1, 2, j-s))
    return tuple(out[i] for i in range(3))


def lattice(k, shift=0):
    """Three-state clock, independent continuous uniform phase and slope."""
    check_width(k)
    s = F(shift)%3
    out = Counter()
    for i in range(k+1):
        poly = band(square(), 1, k, i)
        for j in range(k+5):
            out[(j-2*i)%3] += area(band(poly, 1, k+1, j-s))
    return tuple(out[i] for i in range(3))


def mix(law, weight):
    return tuple(F(1, 3) + weight*(p-F(1, 3)) for p in law)


def randomized(k, offset=0):
    """Actual average over k uniformly chosen last-sensor settings."""
    check_width(k)
    laws = [continuous(F(offset)+F(3*j, k)) for j in range(k)]
    return tuple(sum(col)/k for col in zip(*laws))


def bounds(k):
    check_width(k)
    return F(1, 3)+F(1, 6*k**3), F(1, 3)+F(1, 3*k*(k+1))


def direction(law):
    """Optimal accuracy against uniform reverse residues with equal priors."""
    return sum(max(p, F(1, 3)) for p in law)/2


if __name__ == "__main__":
    for width in (4, 7, 10):
        ceiling, target = bounds(width)
        print(f"width={width} continuous ceiling={float(ceiling):.6%} "
              f"lattice target={float(target):.6%} gap={float(target-ceiling):.6%}")
