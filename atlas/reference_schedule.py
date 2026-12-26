"""Exact finite-horizon schedules for reversible fresh-bit tracking.

Permutations are represented as tuples ``source -> destination``.  A schedule
is returned in execution order, while the dynamic program is most naturally
constructed backwards.
"""

from dataclasses import dataclass
from fractions import Fraction
from itertools import permutations, product
from math import gcd
from typing import Iterable, Sequence


@dataclass(frozen=True)
class Tick:
    """One tick's two source-to-destination permutations."""

    p0: tuple[int, ...]
    p1: tuple[int, ...]


@dataclass(frozen=True)
class Schedule:
    """An optimal schedule and its terminal backward value vector."""

    ticks: tuple[Tick, ...]
    values: tuple[int, ...]
    scale: int
    display: tuple[int, ...]


def reference_schedule(states: int, horizon: int) -> Schedule:
    """Build the exact finite-horizon schedule by backward sorting.

    ``display[i]`` is the score for input 0 at destination ``i`` (+1 on even
    positions and -1 on odd positions). Input 1 receives its negative.  Ties
    use Python's stable sort, making the result reproducible.
    """
    if states < 1 or horizon < 0:
        raise ValueError("states must be positive and horizon nonnegative")
    r = tuple(1 if i % 2 == 0 else -1 for i in range(states))
    v = [0] * states
    scale = 1
    backwards: list[Tick] = []
    for _ in range(horizon):
        p0 = tuple(sorted(range(states), key=lambda i: -(v[i] + scale * r[i])))
        p1 = tuple(sorted(range(states), key=lambda i: -(v[i] - scale * r[i])))
        v = [v[p0[j]] + v[p1[j]] + scale * (r[p0[j]] - r[p1[j]])
             for j in range(states)]
        backwards.append(Tick(p0, p1))
        scale *= 2
    return Schedule(tuple(reversed(backwards)), tuple(v), scale, r)


def expected_total(probabilities: Iterable[Fraction | int | float], horizon: int) -> Fraction:
    """Optimal expected cumulative score for a sorted initial distribution.

    Probabilities are interpreted in descending state order.  ``Fraction`` is
    used throughout (including conversion of integer/float inputs) so callers
    can obtain an exact answer by passing rational values.
    """
    p = tuple(Fraction(x) for x in probabilities)
    if not p or any(x < 0 for x in p) or sum(p) != 1:
        raise ValueError("probabilities must be nonempty, nonnegative, and sum to 1")
    if any(p[i] < p[i + 1] for i in range(len(p) - 1)):
        raise ValueError("probabilities must be sorted in nonincreasing order")
    schedule = reference_schedule(len(p), horizon)
    return sum((x * v for x, v in zip(p, schedule.values)), Fraction(0)) / schedule.scale


def uniform_total(states: int, horizon: int, occupied: int) -> Fraction:
    """Optimal total for a distribution uniform on its first ``occupied`` states."""
    if not 1 <= occupied <= states:
        raise ValueError("occupied must be between 1 and states")
    return expected_total([Fraction(1, occupied)] * occupied + [Fraction(0)] * (states - occupied), horizon)


def forward_total(schedule: Schedule, start: Sequence[Fraction], bits: Sequence[int]) -> Fraction:
    """Expected score for a fixed word (internal test helper)."""
    if len(bits) != len(schedule.ticks) or len(start) != len(schedule.display):
        raise ValueError("wrong input or state dimension")
    dist = list(start)
    score = Fraction(0)
    for tick, bit in zip(schedule.ticks, bits):
        nxt = [Fraction(0)] * len(dist)
        p = tick.p1 if bit else tick.p0
        for source, dest in enumerate(p):
            nxt[dest] += dist[source]
            score += dist[source] * (schedule.display[dest] * (1 if not bit else -1))
        dist = nxt
    return score


def fixed_pair_best(states: int, horizon: int, start: Sequence[Fraction]) -> Fraction:
    """Exhaustively optimize a stationary pair and fixed display (tiny M only)."""
    if states < 1 or horizon < 0:
        raise ValueError("states must be positive and horizon nonnegative")
    if states > 5:
        raise ValueError("exhaustive helper is limited to five states")
    p0s = tuple(permutations(range(states)))
    weights = [Fraction(x) for x in start]
    if len(weights) != states or any(x < 0 for x in weights) or sum(weights) != 1:
        raise ValueError("start must be a probability distribution")
    denominator = 1
    for x in weights:
        denominator = denominator * x.denominator // gcd(denominator, x.denominator)
    initial = [int(x * denominator) for x in weights]
    best = Fraction(-states * horizon)
    for p0 in p0s:
        for p1 in p0s:
            d = initial[:]
            coefficients = [0] * states
            for t in range(horizon):
                n0, n1 = [0] * states, [0] * states
                for src, count in enumerate(d):
                    n0[p0[src]] += count
                    n1[p1[src]] += count
                factor = 1 << (horizon - t - 1)
                for dst in range(states):
                    coefficients[dst] += (n0[dst] - n1[dst]) * factor
                d = [n0[j] + n1[j] for j in range(states)]
            # Choose the fixed display independently at each state.
            value = Fraction(sum(abs(x) for x in coefficients), denominator * (1 << horizon))
            best = max(best, value)
    return best


def four_step_period_two() -> tuple[Fraction, int]:
    """Optimise all four-state two-phase readers over four transitions.

    The start is state zero in phase zero. For each of 24**4 update tuples,
    choose the best display independently at every (phase, destination).
    An observed next bit can only interpolate between the extreme signs.
    """
    best = checked = 0
    for a, b, c, d in product(permutations(range(4)), repeat=4):
        counts = [1, 0, 0, 0]
        signs = [[0] * 4, [0] * 4]
        for t, (zero, one) in enumerate(((a, b), (c, d), (a, b), (c, d))):
            nxt = [0] * 4
            credit = signs[t % 2]
            for i, n in enumerate(counts):
                nxt[zero[i]] += n
                nxt[one[i]] += n
                # Each prefix at tick t has 2**(3-t) completions.
                credit[zero[i]] += n << (3 - t)
                credit[one[i]] -= n << (3 - t)
            counts = nxt
        best = max(best, sum(abs(x) for row in signs for x in row))
        checked += 1
    return Fraction(best, 16), checked


def three_phase() -> tuple[Tick, Tick, Tick]:
    """A fixed period-three programme for the four-transition example."""
    ident = (0, 1, 2, 3)
    middle = (0, 2, 1, 3)
    return (Tick(middle, (1, 3, 0, 2)), Tick(middle, ident),
            Tick(ident, (1, 0, 3, 2)))
