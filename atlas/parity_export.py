"""Export Lean 4 parity refutation certificates from parity_audit witnesses."""
from __future__ import annotations
import sys
from typing import Iterable

try:
    from atlas.parity_audit import audit
except ImportError:
    from parity_audit import audit

_A = (1 << 1000) - 1
_B = _A // 3
CASES: dict[str, list[tuple[int, int]]] = {
    "tetrahedron": [(11, 0), (21, 0), (38, 0), (56, 1)],
    "magic-square": [(7 << (3 * r), 0) for r in range(3)] + [(73 << c, 1) for c in range(3)],
    "large-1000": [(1 << 500, 0), (_A, 0), (_B, 0), (_A ^ _B, 1)],
}

def _fmt(rows: list[tuple[int, int]]) -> str:
    return "[" + ", ".join(f"({m}, {'true' if s else 'false'})" for m, s in rows) + "]"

def export_lean(rows: Iterable[tuple[int, int]]) -> str:
    items = list(rows)
    res = audit(items)
    if res.consistent or res.subset is None:
        raise ValueError("rows are satisfiable")
    witness = [items[i] for i in res.subset]
    return "\n".join((
        "import ParityProof",
        "open DeepThought.ParityProof",
        f"def rows : List (Nat × Bool) := {_fmt(items)}",
        f"def witness : List (Nat × Bool) := {_fmt(witness)}",
        "theorem rejected (f : Nat → Bool) (zero : f 0 = false)",
        "    (linear : ∀ x y, f (x ^^^ y) = (f x ^^ f y)) : ¬ Sat rows f :=",
        "  refute rows witness (by decide) (by decide) f zero linear",
        "",
    ))

def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    if len(args) != 1 or args[0] not in CASES:
        print(f"usage: python atlas/parity_export.py <{'|'.join(CASES)}>", file=sys.stderr)
        return 2
    sys.stdout.write(export_lean(CASES[args[0]]))
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
