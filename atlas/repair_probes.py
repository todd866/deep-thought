"""Reversible clocks with identical visible records and independent flip responses.

A profile is an integer whose bit i selects failure on the flip immediately
before update i+1. The laboratory toggle always preserves the hidden state.
"""

from atlas.repair_access import universal_gate, waiting_times


def _pairs(n, period):
    if (type(n) is not int or type(period) is not int
            or not 2 <= period <= n or n % period):
        raise ValueError("need complete laps with at least two phases")
    for i in range(n):
        depth = i or n
        yield (i, 0), (depth, 1 << (depth - 1))


def device(n, period, profile):
    """Conjugate the complete gate. Only mismatch states change names."""
    if type(profile) is not int or profile < 0 or profile.bit_length() > n:
        raise ValueError("profile must be an unsigned n-bit integer")
    pairs = list(_pairs(n, period))
    blank, gate = universal_gate(n, period, 1)
    rename = {}
    for i, (a, b) in enumerate(pairs):
        if profile & (1 << i):
            rename[True, a] = True, b
            rename[True, b] = True, a
    return (False, blank), {rename.get(x, x): rename.get(y, y) for x, y in gate.items()}


def observe(state, period):
    """Only the flag and countdown phase are exposed."""
    flag, (length, _) = state
    return flag, (-length) % period


def plan(n, period):
    """Compute delays from the known good device alone.

    Each pair specifies how many clean updates to wait before flipping and
    how many further updates to wait after a pass, excluding the probe step.
    """
    blank, base = device(n, period, 0)
    distance = waiting_times(base, {blank})
    return [(i, distance[base[True, (i, 0)]]) for i in range(n)]


def audit(update, timing):
    """Return the first failing update (one-based) or None for a pass.

    The supplied lab function takes a Boolean requesting a physical flip,
    advances one update and returns only the two visible readings.
    """
    for before, after in timing:
        for _ in range(before):
            update(False)
        if update(True)[0]:
            return before + 1
        for _ in range(after):
            update(False)
    return None
