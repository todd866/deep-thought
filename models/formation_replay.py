"""Exact finite-state audit of spontaneous three-block repetition.

The physical state has three w-sized blocks in a ring of 3*w sites.  The
event is that the first row is w-periodic.  We map each row to its differences
between blocks.  Equivalently, this quotients by simultaneous addition of an
identical w-block to all three blocks.  The event survives this quotient, and
every projected state has the same ``2**(2*w)`` original starts.  Thus w=4 is
an exact 2**16-state calculation instead of an enumeration of 2**24 starts.
"""

from collections import Counter
from math import lcm

if __package__:
    from .array_memory import _tick as physical_tick
else:
    from array_memory import _tick as physical_tick


def _rotate(value, width, amount=1):
    amount %= width
    mask = (1 << width) - 1
    return ((value << amount) & mask) | (value >> (width - amount) if amount else 0)


def event(state, w):
    """Whether the first row consists of three identical w-bit blocks."""
    n = 3 * w
    u = state & ((1 << n) - 1)
    return u == _rotate(u, n, w)


def _difference_values(w):
    n = 3 * w
    return frozenset(u ^ _rotate(u, n, w) for u in range(1 << n))


def _project_step(projected, n):
    q, r = projected
    return r, _rotate(q ^ r, n)


def _period(sequence):
    length = len(sequence)
    for p in range(1, length + 1):
        if length % p == 0 and all(sequence[i] == sequence[i % p] for i in range(length)):
            return p
    raise AssertionError("unreachable")


def analyze(w):
    """Return exact event statistics, weighted back to all physical starts.

    ``first_hit`` counts the first event time for every start that ever hits.
    ``visit_period`` counts projected starts by (event-period, event-count).
    ``always_in_event`` counts starts whose projected trajectory is always in
    the event.  All counts include the uniform fibre multiplicity.
    """
    if type(w) is not int or not 1 <= w <= 4:
        raise ValueError("w must be an integer in 1..4")
    n = 3 * w
    differences = _difference_values(w)
    unvisited = {(q, r) for q in differences for r in differences}
    projected_count = len(unvisited)
    multiplicity = 1 << (2 * w)
    if projected_count * multiplicity != 1 << (2 * n):
        raise AssertionError("fibre sizes do not account for every initial state")
    first_hit = Counter()
    visit_period = Counter()
    ever = always = 0
    while unvisited:
        start = next(iter(unvisited))
        cycle = []
        state = start
        while state in unvisited:
            unvisited.remove(state)
            cycle.append(state)
            state = _project_step(state, n)
        if state != start:
            raise AssertionError("projected transition is not a permutation cycle")
        marks = [q == 0 for q, _ in cycle]
        period = _period(marks)
        count = sum(marks[:period])
        visit_period[(period, count)] += len(cycle) * multiplicity
        if count == period:
            always += len(cycle) * multiplicity
        if count:
            ever += len(cycle) * multiplicity
            for i in range(len(cycle)):
                if marks[i]:
                    first_hit[0] += multiplicity
                else:
                    for distance in range(1, len(cycle) + 1):
                        if marks[(i + distance) % len(cycle)]:
                            first_hit[distance] += multiplicity
                            break
    total = 1 << (6 * w)
    return {
        "w": w,
        "sites": n,
        "projected_states": projected_count,
        "total_starts": total,
        "ever_hitting": ever,
        "ever_fraction": (ever, total),
        "never_hitting": total - ever,
        "always_in_event": always,
        "first_hit": dict(sorted(first_hit.items())),
        "visit_period": dict(sorted(visit_period.items())),
        "global_event_period": lcm(*(key[0] for key in visit_period)),
    }


def literal_components(w):
    """Literal all-start replay for the small w=1,2 cross-check."""
    if w not in (1, 2):
        raise ValueError("literal cross-check is limited to w=1,2")
    n = 3 * w
    limit = 1 << (2 * n)
    result = Counter()
    for raw in range(limit):
        state = raw
        seen = set()
        first = None
        while state not in seen:
            seen.add(state)
            if event(state, w):
                first = len(seen) - 1
                break
            bits = [(state >> bit) & 1 for bit in range(2 * n)]
            next_rows = physical_tick(bits, n)
            next_bits = next_rows[0] + next_rows[1]
            state = sum(bit << index for index, bit in enumerate(next_bits))
        if first is not None:
            result[first] += 1
    return dict(sorted(result.items()))


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("w", type=int, nargs="?", default=None)
    args = parser.parse_args()
    widths = (args.w,) if args.w is not None else range(1, 5)
    for width in widths:
        print(analyze(width))


if __name__ == "__main__":
    main()
