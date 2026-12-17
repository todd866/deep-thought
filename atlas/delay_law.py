# atlas/delay_law.py
"""Reversible linear binary dynamics pullback prediction vs cyclic rotation."""
from __future__ import annotations
from functools import reduce
from operator import xor
try:
    from atlas.parity_query import QueryResult, classify
except ImportError:
    from parity_query import QueryResult, classify

def is_invertible(update: tuple[int, ...]) -> bool:
    if not isinstance(update, tuple) or not update:
        return False
    limit, pivots = 1 << len(update), {}
    for row in update:
        if type(row) is not int or not (0 <= row < limit):
            return False
        while row and (p := row.bit_length() - 1) in pivots:
            row ^= pivots[p]
        if not row:
            return False
        pivots[row.bit_length() - 1] = row
    return True

def _validate(update: tuple[int, ...], mask: int) -> None:
    if not is_invertible(update):
        raise ValueError("update must be invertible")
    if type(mask) is not int or not (0 <= mask < (1 << len(update))):
        raise ValueError("invalid mask")

def _pull(update: tuple[int, ...], mask: int) -> int:
    return reduce(xor, (r for i, r in enumerate(update) if mask >> i & 1), 0)

def pullback(update: tuple[int, ...], mask: int) -> int:
    _validate(update, mask)
    return _pull(update, mask)

def step_state(update: tuple[int, ...], state: int) -> int:
    _validate(update, state)
    return sum((((state & r).bit_count() & 1) << i) for i, r in enumerate(update))

def classify_history(update: tuple[int, ...], sensor: int, history: tuple[int, ...], step: int | None = None) -> QueryResult:
    _validate(update, sensor)
    if not isinstance(history, tuple):
        raise ValueError("history must be a tuple")
    t = len(history) if step is None else step
    if type(t) is not int or t < 0:
        raise ValueError("invalid step")
    masks = [sensor]
    for _ in range(max(len(history) - 1, t)):
        masks.append(_pull(update, masks[-1]))
    return classify(zip(masks, history), masks[t])

def first_prediction_time(update: tuple[int, ...], sensor: int) -> int:
    _validate(update, sensor)
    return next(t for t in range(len(update) + 1) if classify_history(update, sensor, (0,) * t).status == "forced")

def cyclic_shift(n: int) -> tuple[int, ...]:
    if type(n) is not int or n < 1:
        raise ValueError("n must be >= 1")
    return tuple(1 << ((i + 1) % n) for i in range(n))

def rotation_word(k: int) -> tuple[int, ...]:
    if type(k) is not int or k < 0:
        raise ValueError("k must be >= 0")
    return (1,) + (0,) * k + (1,) + (0,) * (k + 1)

def classify_rotation(word: tuple[int, ...], history: tuple[int, ...], step: int | None = None) -> tuple[str, int | None]:
    if not isinstance(word, tuple) or not word or not isinstance(history, tuple):
        raise ValueError("invalid rotation query")
    t = len(history) if step is None else step
    if type(t) is not int or t < 0 or any(type(b) is not int or b not in (0, 1) for b in (*word, *history)):
        raise ValueError("invalid rotation query")
    n = len(word)
    vals = {word[(s + t) % n] for s in range(n) if all(word[(s + i) % n] == b for i, b in enumerate(history))}
    return ("inconsistent", None) if not vals else ("forced", next(iter(vals))) if len(vals) == 1 else ("open", None)
