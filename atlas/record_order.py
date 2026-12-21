"""Audit a complete finite family of allowed event sets for pairwise prerequisites."""
from dataclasses import dataclass
from itertools import combinations


@dataclass(frozen=True)
class Audit:
    needs: frozenset
    missing: frozenset | None
    reason: str
    witnesses: tuple = ()


def audit(events, records):
    universe = frozenset(events)
    family = list(dict.fromkeys(map(frozenset, records)))
    allowed = set(family)
    if any(not s <= universe for s in family):
        raise ValueError("unknown event")
    needs = frozenset((i, j) for i in universe for j in universe
                      if all(j not in s or i in s for s in family))
    for required in (frozenset(), universe):
        if required not in allowed:
            return Audit(needs, required, "endpoint")
    for a, b in combinations(family, 2):
        for value, reason in ((a | b, "union"), (a & b, "intersection")):
            if value not in allowed:
                return Audit(needs, value, reason, (a, b))
    return Audit(needs, None, "exact")
