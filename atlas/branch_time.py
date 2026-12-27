"""Reversible binary-tree XOR clock on ternary heap-ordered states."""
from __future__ import annotations
from collections.abc import Iterable


def _is_bit(v: object) -> bool:
    return type(v) is int and v in (0, 1)


def _nonneg_int(v: object, name: str) -> int:
    if type(v) is not int or v < 0:
        raise ValueError(f"{name} must be a non-negative int")
    return v


def _seq(xs: Iterable[object], name: str) -> tuple[object, ...]:
    if isinstance(xs, (str, bytes, bytearray)):
        raise ValueError(f"{name} must not be text or bytes")
    try:
        return tuple(xs)
    except TypeError as exc:
        raise ValueError(f"{name} must be iterable") from exc


def _bits(bits: Iterable[int], *, pow2: bool = False) -> tuple[int, ...]:
    seq = _seq(bits, "bits")
    if not all(_is_bit(b) for b in seq):
        raise ValueError("bits must contain only 0 or 1")
    if pow2 and (not seq or (len(seq) & (len(seq) - 1)) != 0):
        raise ValueError("leaf count must be a power of 2")
    return seq  # type: ignore[return-value]


def _state(state: Iterable[int | None]) -> tuple[int | None, ...]:
    seq = _seq(state, "state")
    if not seq or (len(seq) & (len(seq) + 1)) != 0:
        raise ValueError("state length must be 2^(d+1) - 1")
    if not all(v is None or _is_bit(v) for v in seq):
        raise ValueError("state nodes must be None, 0, or 1")
    return seq  # type: ignore[return-value]


def _toggle(val: int | None, left: int | None, right: int | None) -> int | None:
    if left is None or right is None:
        return val
    x = left ^ right
    return x if val is None else (None if val == x else val)


def parity(bits: Iterable[int]) -> int:
    return sum(_bits(bits)) & 1


def prepare(bits: Iterable[int]) -> tuple[int | None, ...]:
    leaves = _bits(bits, pow2=True)
    return (None,) * (len(leaves) - 1) + leaves


def step(state: Iterable[int | None]) -> tuple[int | None, ...]:
    cur = _state(state)
    m = len(cur) // 2
    return tuple(_toggle(cur[i], cur[2 * i + 1], cur[2 * i + 2]) for i in range(m)) + cur[m:]


def undo(state: Iterable[int | None]) -> tuple[int | None, ...]:
    out = list(_state(state))
    for i in range(len(out) // 2 - 1, -1, -1):
        out[i] = _toggle(out[i], out[2 * i + 1], out[2 * i + 2])
    return tuple(out)


def root_trace(state: Iterable[int | None], steps: int) -> tuple[int | None, ...]:
    cur, out = _state(state), []
    for _ in range(_nonneg_int(steps, "steps")):
        out.append(cur[0])
        cur = step(cur)
    return tuple(out)


def root_record(bits: Iterable[int], t: int) -> int | None:
    leaves, tick = _bits(bits, pow2=True), _nonneg_int(t, "t")
    d = len(leaves).bit_length() - 1
    return parity(leaves) if (tick & d) == d else None


def root_period(depth: int) -> int:
    return 1 << _nonneg_int(depth, "depth").bit_length()
