"""Maximum winding ambiguity over records for fixed gaps, in units of pi."""
from fractions import Fraction as F
from math import floor
from itertools import accumulate


def witnesses(gaps, tolerance):
    """Return exact angle lifts for every winding of one extremal wheel record.

    Each gap bounds absolute angular displacement divided by pi.
    Tolerance is arcsin(epsilon/sqrt(2c)) divided by pi.
    The common measurement is the matrix midpoint of the extreme lifts.
    """
    sizes, d = tuple(map(F, gaps)), F(tolerance)
    if not 0 <= d < F(1, 2) or any(x < 0 for x in sizes):
        raise ValueError("need nonnegative gaps and 0 <= tolerance < 1/2")
    reach = [F(0)]
    for x in sizes:
        top = reach[-1] + x
        reach.append(min(top, floor(top + d) + d))
    # Each closed lift must end at an even integer.
    span = min(floor(reach[-1]), 2*floor(sum(sizes, F(0))/2))
    half = [min(h, F(span)) for h in reach]
    # Spend spare motion on a common half-turn if span is odd.
    remaining = F(span % 2)
    mean = [F(0)]
    for i, x in enumerate(sizes):
        move = min(remaining, x - (half[i+1] - half[i]))
        mean.append(mean[-1] + move)
        remaining -= move
    assert remaining == 0
    low = [m-h for m, h in zip(mean, half)]
    high = [m+h for m, h in zip(mean, half)]
    return [tuple(min(a+2*j, b) for a, b in zip(low, high))
            for j in range(span+1)]


def _weights(total, interior, tolerance):
    s, d = F(total), F(tolerance)
    if type(interior) is not int or interior < 0 or s < 0 or not 0 <= d < F(1, 2):
        raise ValueError("need nonnegative duration and integer count, 0 <= tolerance < 1/2")
    width = 1 - 2*d
    k = max(0, floor(s - interior*width))
    weights = [width]*(interior+1)
    weights[0] += d
    weights[-1] += d+k
    return weights, 1 + min(k, 2*floor(s/2))


def design(total, interior, tolerance):
    """Optimal gaps and maximum compatible winding count, with rational inputs.

    total is V*T/(pi*sqrt(2c)). Both endpoints are sampled. interior
    counts additional observations. Units of tolerance match witnesses().
    """
    weights, labels = _weights(total, interior, tolerance)
    scale = F(total)/sum(weights)
    return tuple(scale*w for w in weights), labels


def sampling_times(total, interior, tolerance):
    """Strictly increasing optimal times on [0, 1], even at zero speed."""
    weights, _ = _weights(total, interior, tolerance)
    mass = sum(weights)
    return tuple(t/mass for t in accumulate(weights, initial=F(0)))
