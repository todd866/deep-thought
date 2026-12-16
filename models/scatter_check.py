"""Exact scattering on an open line and on a finite feedback loop.

Tick zero is the initial state. A line stores just the incoming prefix needed
for the experiment. In a loop the emitted end feeds the same FIFO back.
"""
from collections import deque
from dataclasses import dataclass
from fractions import Fraction as F

Vector = tuple[F, ...]
INITIAL = (F(1), F(1), F(-1))
ZERO = (F(0),) * 3


def mix(v: Vector, u: Vector) -> tuple[Vector, Vector]:
    """ScatterGate.mix, with independent means for the two vectors."""
    if not v or len(v) != len(u):
        raise ValueError("expected nonempty vectors of equal length")
    a, b = sum(v, F()) / len(v), sum(u, F()) / len(u)
    residuals = [(x - a, y - b) for x, y in zip(v, u)]
    return (tuple(a + (3*x + 4*y) / 5 for x, y in residuals),
            tuple(b + (4*x - 3*y) / 5 for x, y in residuals))


def sq(v: Vector) -> F:
    return sum((x*x for x in v), F())


class Line:
    """Keep all emitted cells so the inverse uses only the current state."""

    def __init__(self, v: Vector, cells, *, feedback=False):
        self.v = v
        self.incoming = deque(cells)
        self.outgoing = self.incoming if feedback else deque()

    def step(self):
        self.v, emitted = mix(self.v, self.incoming[0])
        self.incoming.popleft()
        self.outgoing.append(emitted)

    def undo(self):
        self.v, recovered = mix(self.v, self.outgoing[-1])
        self.outgoing.pop()
        self.incoming.appendleft(recovered)

    def energy(self) -> F:
        total = sq(self.v) + sum(map(sq, self.incoming))
        if self.outgoing is not self.incoming:
            total += sum(map(sq, self.outgoing))
        return total

    def state(self):
        return self.v, tuple(self.incoming), tuple(self.outgoing)


@dataclass(frozen=True)
class Comparison:
    first_positive: int | None
    first_difference: int | None
    first_loss: int | None
    open_v: Vector
    loop_v: Vector


def compare(length: int) -> Comparison:
    """Run through the first return, check total energy and rewind both systems."""
    if length < 1:
        raise ValueError("a feedback loop needs at least one cell")
    line = Line(INITIAL, [ZERO] * (length + 1))
    loop = Line(INITIAL, [ZERO] * length, feedback=True)
    starts = [line.state(), loop.state()]
    positive = difference = loss = None
    for tick in range(1, length + 2):
        line.step()
        loop.step()
        if difference is None and line.v != loop.v:
            difference = tick
        if positive is None and min(loop.v) > 0:
            positive = tick
        if positive is not None and loss is None and min(loop.v) <= 0:
            loss = tick
    result = Comparison(positive, difference, loss, line.v, loop.v)
    for run, start in zip((line, loop), starts):
        if run.energy() != sq(INITIAL):
            raise ArithmeticError("total energy changed")
        for _ in range(length + 1):
            run.undo()
        if run.state() != start:
            raise ArithmeticError("inverse failed to restore all cells")
    return result


if __name__ == "__main__":
    print("cells", "first all positive", "first difference", "first loss", sep="\t")
    for size in (3, 10, 100, 1000):
        r = compare(size)
        print(size, r.first_positive, r.first_difference, r.first_loss, sep="\t")
