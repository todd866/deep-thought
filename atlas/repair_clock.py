"""Finite reversible clocks that protect a disturbed display.

Hidden states are (countdown phase, age mask). The low bit is newest.
The gate is a table indexed by (disturbed flag, hidden state).
"""

from itertools import combinations

from atlas.repair_archive import capacity


def _check(n, period, r):
    if (any(type(x) is not int for x in (n, period, r))
            or not 1 <= period <= n or r < 0):
        raise ValueError("require 1 <= period <= horizon and a nonnegative budget")


def cost(n, period, r):
    _check(n, period, r)
    return sum(capacity(n - j, r) for j in range(period))


def schedules(n, r):
    """Enumerate only legal masks, including the empty one."""
    for weight in range(min(n, r) + 1):
        for ages in combinations(range(n), weight):
            yield sum(1 << age for age in ages)


def device(n, period, r, padding=0):
    """Return the blank and a complete permutation for small finite examples.

    The oldest phase block can contain a chosen pattern when the budget
    leaves enough room. No phase or time is supplied to the running gate.
    """
    _check(n, period, r)
    if (type(padding) is not int or padding < 0 or padding.bit_length() > period
            or padding.bit_count() > max(0, r - (n - period))):
        raise ValueError("padding cannot displace a permitted disturbance")
    hidden = [(j, w) for j in range(period) for w in schedules(n - j, r)]
    blank = n % period, sum(padding << (period * i) for i in range(n // period))
    gate = {}
    # Set the unique edge leading to each corrected output.
    for j, w in hidden:
        prior = w >> 1
        if j == period - 1:
            prior |= padding << (n - period)
        gate[bool(w & 1), ((j + 1) % period, prior)] = False, (j, w)
    # The unspecified inputs can go to the mismatch states in any order.
    free = ((bit, h) for h in hidden for bit in (False, True) if (bit, h) not in gate)
    for source, target in zip(free, hidden, strict=True):
        gate[source] = True, target
    return blank, gate
