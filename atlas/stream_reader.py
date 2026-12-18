"""One-pass memory for detecting a collective phase. State counts, not bits."""
from math import pi, sin


def retention(width):
    if width < 1:
        raise ValueError("positive state count required")
    if width == 1:
        return 0.
    x = pi/width
    return sin(x)/x


def optimum(n, width):
    if n < 2:
        raise ValueError("at least two coordinates required")
    return 2/pi * retention(width)**(n-1)


def states(n, contrast):
    if not 0 < contrast < 2/pi:
        raise ValueError("target must be strictly inside the joint limit")
    lo, hi = 1, 2
    while optimum(n, hi) < contrast:
        hi *= 2
    while hi-lo > 1:
        mid = (hi+lo)//2
        if optimum(n, mid) >= contrast:
            hi = mid
        else:
            lo = mid
    return hi


def bit_update(state, bit, place, width=64):
    return (state + (bit << place)) % width


def read(indices, width):
    """Even-width equal bins. First n-1 grids centred at zero modulo one bin.
    The last grid starts at a cosine zero, so all decision boundaries align.
    """
    if width < 2 or width % 2:
        raise ValueError("even width required")
    acc = 0
    for digit in indices:
        acc = (acc+digit) % width
    # Last bin centres are -pi/2 + (acc + 1/2)*2*pi/width.
    return 1 if acc < width//2 else -1
