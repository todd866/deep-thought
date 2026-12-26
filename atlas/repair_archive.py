"""Reversible protection of a visible mismatch bit. Age zero is the low bit."""

from math import comb

from atlas.wire_reversible import history, reversible_step


def capacity(t, r):
    """Number of hidden states needed to hide at most r flips in t steps."""
    if type(t) is not int or type(r) is not int or min(t, r) < 0:
        raise ValueError("horizon and flip budget must be nonnegative integers")
    return sum(comb(t, i) for i in range(min(t, r) + 1))


def step(t, r, bit, mask, *, reverse=False):
    """Rotate on each permitted weight layer. Fix the overflow layer."""
    if (type(t) is not int or type(r) is not int or t < 1 or r < 0
            or type(bit) is not bool or type(mask) is not int
            or mask < 0 or mask.bit_length() > t or mask.bit_count() > r):
        raise ValueError("need a positive horizon, Boolean and valid age mask")
    if bit and mask.bit_count() == r:
        return bit, mask
    if reverse:
        return bool(mask & 1), (mask >> 1) | (bit << (t - 1))
    return bool(mask >> (t - 1)), ((mask << 1) | bit) & ((1 << t) - 1)


def wire_step(samples, k, bit, mask, t, r, flip, *, reverse=False):
    """Flip before advancing. Supply the same flip to invert the entire step.

    The gate sees the mismatch alone. The wire provides a reference, so
    this is a full-state construction, with no restriction to local taps.
    """
    if type(bit) is not bool or type(flip) is not bool:
        raise ValueError("the flag and disturbance must be Boolean")
    word = tuple(samples)
    if reverse:
        reference = history(word, k)
        incoming, previous = step(t, r, bit ^ reference, mask, reverse=True)
        old, restored = reversible_step(word, k, incoming ^ reference, reverse=True)
        return old, restored ^ flip, previous
    new, candidate = reversible_step(word, k, bit ^ flip)
    reference = history(new, k)
    residual, updated = step(t, r, candidate ^ reference, mask)
    return new, reference ^ residual, updated
