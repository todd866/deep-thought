"""A single binary observation per trial with the question and setting retained."""
from fractions import Fraction as F

if __package__:
    from .square_replies import from_projections
else:
    from square_replies import from_projections

EDGES = (((0, 2), (1, 3)), ((0, 1), (2, 3)), ((0, 3), (1, 2)))


def observation(col, alice, bob):
    """Apply after play to either informative row, numbered 1 and 2."""
    return int(alice[col] == bob[1])


def projections(rates):
    """Rates keyed by (row, column), conditional on this phase setting."""
    out = {}
    for col, (left, right) in enumerate(EDGES):
        u, v = (2*F(rates[row, col])-1 for row in (1, 2))
        if max(abs(u), abs(v)) > 1:
            raise ValueError("invalid conditional probability")
        out[left], out[right] = u-v, u+v
    return out


def recover(blank, rotated):
    return from_projections(projections(blank), projections(rotated))
