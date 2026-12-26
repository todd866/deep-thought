"""Local recovery identities for the binary reversible tree knot."""

from __future__ import annotations

from atlas.record_knot import Node, State, ball, evolve


def recovery_taps(n: int) -> tuple[tuple[str, Node], ...]:
    """Return the one-channel-per-site taps recovering the initial root ``b``."""
    if n < 0:
        raise ValueError("n must be nonnegative")
    return tuple(
        (("A" if len(node) % 2 == n % 2 else "B"), node)
        for node in sorted(ball(radius=n))
    )


def recover_root_b(snapshot: State, n: int) -> int:
    """Recover the initial root bit ``b`` from ``F**(n+1)(a,b)`` over GF(2)."""
    a, b = snapshot
    return sum(node in (a if channel == "A" else b)
               for channel, node in recovery_taps(n)) & 1


def inverse_single_bit_witness(channel: str, node: Node, n: int) -> int:
    """Return the recovered bit from a one-bit snapshot witness."""
    if channel not in {"A", "B"}:
        raise ValueError("channel must be A or B")
    snapshot: State = ({node} if channel == "A" else set(),
                       {node} if channel == "B" else set())
    return int(() in evolve(snapshot, -(n + 1))[1])
