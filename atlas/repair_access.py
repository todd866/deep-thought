"""Compare autonomous recovery from one orbit with access from every state."""

from collections import deque

from atlas.repair_entry import return_gate


def universal_gate(n, period, r):
    """Join every path ending at a free input into one permutation cycle."""
    blank, gate = return_gate(n, period, r)
    marks = [x for x in gate if x[0]]
    # Every marked state heads a path. Each corrected edge increases
    # length unless its source already carries a mismatch.
    for i, mark in enumerate(marks):
        end = mark
        while not gate[end][0]:
            end = gate[end]
        gate[end] = marks[(i + 1) % len(marks)]
    return blank, gate


def relative_gate(n, period, r):
    """Use an independent phase dial and the one-phase repair computation."""
    if type(period) is not int or not 1 <= period <= n:
        raise ValueError("require a positive period no larger than the horizon")
    blank, base = universal_gate(n, 1, r)
    gate = {(bit, (h, p)): (out, (z, (p + 1) % period))
            for (bit, h), (out, z) in base.items() for p in range(period)}
    return {(False, (blank, p)) for p in range(period)}, gate


def waiting_times(gate, targets):
    """Count undisturbed updates to the first hit, including zero.

    Configurations missing from the result never hit the target set.
    """
    inverse = {y: x for x, y in gate.items()}
    if len(inverse) != len(gate) or gate.keys() != inverse.keys():
        raise ValueError("expected a permutation of the full state space")
    found = dict.fromkeys(targets, 0)
    if not found.keys() <= gate.keys():
        raise ValueError("unknown target state")
    pending = deque(found)
    while pending:
        y = pending.popleft()
        x = inverse[y]
        if x not in found:
            found[x] = found[y] + 1
            pending.append(x)
    return found
