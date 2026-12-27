"""Recover a minimum reversible simulator from one reading per input."""

from atlas.goal_hold import _check, build


def probe(machine):
    """The first sample after the specified horizon for each preparation."""
    return tuple(machine.run(x, machine.h+1)[-1] for x in range(len(machine.f)))


def reconstruct(f, h, readings):
    """Return a canonical machine or reject an impossible extra row.

    This checks compatibility with minimum hardware. It cannot verify
    that a black box actually has the minimum number of states.
    """
    f, readings = tuple(f), tuple(readings)
    _check(f, h)
    if not h or len(readings) != len(f) or any(type(y) is not int for y in readings):
        raise ValueError("positive horizon and one reading per input required")
    image = set(f)
    route = tuple(f[x] if y in image else y for x, y in enumerate(readings))
    machine = build(f, h, routing=route)
    if probe(machine) != readings:
        raise ValueError("inconsistent extra reading on an ordinary edge")
    return machine


if __name__ == "__main__":
    example = reconstruct((0, 0, 0, 0), 4, (2, 0, 3, 1))
    for i in range(4):
        print(i, *example.run(i, 5))
