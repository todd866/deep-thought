"""Paired offsets, fixed before sampling. Bounds in probability units."""
from fractions import Fraction

from models.square_dwell import SCALE, bands, radial_bound


def smoothing_cost(coherence):
    # Two groups of 511 remaining trials, each with fair component 3/5.
    peak_squared = Fraction(5, 3*512)
    return 2*peak_squared*512*(1-coherence**2)/100


def bounds():
    table = bands(1024)
    cost = smoothing_cost(Fraction(49, 50))
    for steady in (True, False):
        unit = 10**8
        r = 70710678 if steady else unit
        mass = min(radial_bound(1024, 128, Fraction(j*r, 200*unit),
                                Fraction((j+1)*(r+int(steady)), 200*unit),
                                steady, table) for j in range(196, 200))
        yield Fraction(mass, SCALE**2) - cost


if __name__ == "__main__":
    print([v*10000//1 for v in bounds()], "basis points (rounded down)")
