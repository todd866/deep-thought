# atlas/flash_packing.py
from collections.abc import Collection, Sequence
from dataclasses import dataclass
from itertools import accumulate

@dataclass(frozen=True)
class FlashAudit:
    total_states: int
    flashes: int
    delayed_returns: int
    lower_bound: int
    first_return_gaps: dict[int, int]
    excess_gap: int
    flash_free_cycles: tuple[tuple[int, ...], ...]
    flash_free_states: int
    slack: int

def is_permutation(step: Sequence[int]) -> bool:
    return len(set(step)) == len(step) and all(type(x) is int and 0 <= x < len(step) for x in step)

def advance(step: Sequence[int], state: int, steps: int) -> int:
    for _ in range(steps):
        state = step[state]
    return state

def is_quiet(step: Sequence[int], flashes: Collection[int], k: int) -> bool:
    if k < 0:
        raise ValueError("k must be >= 0")
    marks = frozenset(flashes)
    return all(advance(step, s, t) not in marks for s in marks for t in range(1, k + 1))

def audit_permutation(perm: Sequence[int], flashes: Collection[int], k: int) -> FlashAudit:
    n, marks = len(perm), frozenset(flashes)
    if k < 0 or not is_permutation(perm) or any(type(x) is not int or x < 0 or x >= n for x in marks):
        raise ValueError("requires k >= 0, permutation, and in-range flashes")
    seen, gaps, free = set(), {}, []
    for s in range(n):
        if s not in seen:
            cyc = []
            while s not in seen:
                seen.add(s)
                cyc.append(s)
                s = perm[s]
            hits = [i for i, x in enumerate(cyc) if x in marks]
            if not hits:
                free.append(tuple(cyc))
            for i, pos in enumerate(hits):
                gaps[cyc[pos]] = (hits[(i + 1) % len(hits)] - pos) % len(cyc) or len(cyc)
    if any(g < k + 1 for g in gaps.values()):
        raise ValueError("permutation violates k-step quiet condition")
    delayed = sum(g > k + 1 for g in gaps.values())
    bound = (k + 1) * len(marks) + delayed
    excess = sum(max(0, g - (k + 2)) for g in gaps.values())
    free_states = sum(len(c) for c in free)
    return FlashAudit(n, len(marks), delayed, bound, gaps, excess, tuple(free), free_states, n - bound)

def sharp_cyclic_example(flashes: int, delayed: int, k: int) -> tuple[tuple[int, ...], frozenset[int]]:
    if flashes <= 0 or not (0 <= delayed <= flashes) or k < 0:
        raise ValueError("requires flashes > 0, 0 <= delayed <= flashes, k >= 0")
    n = (k + 1) * flashes + delayed
    gaps = [k + 1] * (flashes - delayed) + [k + 2] * delayed
    return tuple((i + 1) % n for i in range(n)), frozenset(accumulate(gaps[:-1], initial=0))

def non_injective_counterexample(k: int) -> tuple[tuple[int, ...], frozenset[int]]:
    if k < 1:
        raise ValueError("requires k >= 1")
    return (3, 2, *range(3, k + 3), 0), frozenset({0, 1})
