# atlas/parity_query.py
"""Classify parity queries over GF(2) and export standalone Lean 4 certificates."""
from __future__ import annotations

import sys
from typing import Iterable, NamedTuple

try:
    from atlas.parity_audit import audit
    from atlas.parity_export import export_lean
    from atlas.triangle_learning import certificate
except ImportError:
    from parity_audit import audit
    from parity_export import export_lean
    from triangle_learning import certificate


class QueryResult(NamedTuple):
    """Outcome of classifying parity query q against signed parity rows.

    status  'inconsistent', 'forced', or 'open'
    value   forced parity (0 or 1) when 'forced', else None
    subset  sorted row indices for contradiction or derivation, else None
    word    satisfying assignment when 'forced', else None
    words   (u, v) satisfying assignments with query parity (0, 1) when 'open', else None
    """

    status: str
    value: int | None
    subset: tuple[int, ...] | None
    word: int | None
    words: tuple[int, int] | None


def _mask(bits: Iterable[int]) -> int:
    return sum(1 << v for v in bits)


def _bit_positions(mask: int) -> tuple[int, ...]:
    bits = []
    while mask:
        lsb = mask & -mask
        bits.append(lsb.bit_length() - 1)
        mask ^= lsb
    return tuple(bits)


def _fmt(rows: list[tuple[int, int]]) -> str:
    return "[" + ", ".join(f"({m}, {'true' if s else 'false'})" for m, s in rows) + "]"


_RING = [(_mask((i, 4 + 2 * i, 5 + 2 * i)), 0) for i in range(4)]
_FILLED = _RING + [(_mask((0, 1, 12)), 1), (_mask((2, 3, 12)), 0)]
_INCONSISTENT = _FILLED + [(15, 0)]

CASES: dict[str, tuple[list[tuple[int, int]], int]] = {
    "ring": (_RING, 15),
    "filled": (_FILLED, 15),
    "inconsistent": (_INCONSISTENT, 15),
}


def classify(rows: Iterable[tuple[int, int]], q: int) -> QueryResult:
    """Audit rows first to avoid vacuous reasoning, then classify query mask q."""
    if type(q) is not int or q < 0:
        raise ValueError("query mask must be a non-negative integer")
    items = list(rows)
    res = audit(items)
    if not res.consistent:
        return QueryResult("inconsistent", None, res.subset, None, None)
    assert res.word is not None
    triples = [_bit_positions(mask) for mask, _ in items]
    forced, data = certificate(triples, q)
    if forced:
        subset = _bit_positions(data)
        value = 0
        for i in subset:
            value ^= items[i][1]
        return QueryResult("forced", value, subset, res.word, None)
    w = res.word
    w2 = w ^ data
    words = (w, w2) if (w & q).bit_count() % 2 == 0 else (w2, w)
    return QueryResult("open", None, None, None, words)


def export_query(rows: Iterable[tuple[int, int]], q: int) -> str:
    """Return standalone Lean 4 source certifying forced, open, or inconsistent."""
    items = list(rows)
    res = classify(items, q)
    if res.status == "inconsistent":
        return export_lean(items)
    lines = [
        "import ParityQuery",
        "open DeepThought.ParityProof DeepThought.ParityQuery",
        f"def rows : List (Nat × Bool) := {_fmt(items)}",
    ]
    if res.status == "forced":
        assert res.subset is not None and res.value is not None and res.word is not None
        witness = [items[i] for i in res.subset]
        b = "true" if res.value else "false"
        lines.append(f"def witness : List (Nat × Bool) := {_fmt(witness)}")
        lines.append(
            f"theorem answer : Forced rows {q} {b} := "
            f"forceBit rows witness {q} {b} {res.word} (by decide) (by decide) (by decide)"
        )
    else:
        assert res.words is not None
        u, v = res.words
        lines.append(
            f"theorem answer : OpenBit rows {q} := "
            f"openBit rows {q} {u} {v} (by decide) (by decide) (by decide) (by decide)"
        )
    lines.append("")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    if len(args) != 1 or args[0] not in CASES:
        print(f"usage: python3 atlas/parity_query.py <{'|'.join(CASES)}>", file=sys.stderr)
        return 2
    rows, q = CASES[args[0]]
    sys.stdout.write(export_query(rows, q))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
