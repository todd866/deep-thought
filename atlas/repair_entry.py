"""An exact ready state entered through a mismatch, with no reset input."""

from math import comb

from atlas.repair_archive import capacity
from atlas.repair_clock import cost, schedules


def entry_cost(n, period, r):
    """Minimum hidden state count with a mismatched predecessor of the blank."""
    return cost(n, period, r) + comb(n - period + 1, r + 1)


def delay_cost(n, period, r):
    """Minimum when the first clean lap must end away from the blank."""
    via_flip = entry_cost(n, period, r)
    two_laps = sum(capacity(n - j, r) for j in range(min(n + 1, 2 * period)))
    return min(via_flip, two_laps)


def return_gate(n, period, r):
    """Build a minimal device with the shortest autonomous return.

    Each hidden state is (length, mask) of the remaining word after
    stripping any leading copies of 00...01 of the given period.
    Age zero is the least significant bit. Step by table lookup alone.
    """
    expected = entry_cost(n, period, r)
    states = [(t, w) for t in range(n + 1) for w in schedules(t, r)
              if t < period or w >> (t - period) != 1]
    if len(states) != expected:
        raise AssertionError("incorrect number of reduced words")
    blank = 0, 0
    incoming = True, (period - 1, 0)
    gate = {incoming: (False, blank)}
    for t, w in states:
        if t:
            gate[bool(w & 1), (t - 1, w >> 1)] = False, (t, w)
    # On the first unprotected update from an undisturbed start,
    # route the all-clean history into the blank's unique predecessor.
    gate[False, (n, 0)] = incoming
    unused = ((f, x) for x in states for f in (False, True) if (f, x) not in gate)
    outputs = ((True, x) for x in states if x != incoming[1])
    gate.update(zip(unused, outputs, strict=True))
    return blank, gate
