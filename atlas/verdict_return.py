"""One prepared recorder. Every subsequent intervention is forward only."""

from dataclasses import dataclass, field
from math import lcm

from atlas.verdict_depth import trials


def compile_audit(budgets, spare):
    if type(spare) is not int or spare < 0:
        raise ValueError("need an upper bound on spare states")
    tape = tuple(trials(budgets, spare+1))
    return Controller(tape, 1+sum(budgets.values())+spare, lcm(*range(1, spare+2)))


@dataclass(frozen=True)
class Controller:
    tape: tuple
    size: int
    returns: int
    modulus: int = field(init=False)
    deadline: int = field(init=False)

    # State: trial, position, blank visit, copy counter, error count.
    start = (0, 0, 0, 0, 0)

    def __post_init__(self):
        if self.size < 1 or self.returns < 1 or not self.tape:
            raise ValueError("need positive bounds and at least one trial")
        if any(not w or len(y) != len(w)+1 or y[0] is not None for w, y in self.tape):
            raise ValueError("need nonempty trials with a blank and one display per input")
        length = sum(len(w) for w, _ in self.tape)
        # At most one scored copy and one failed counter check per trial.
        object.__setattr__(self, 'modulus', 1 + length + len(self.tape))
        object.__setattr__(self, 'deadline', 2 * self.returns * self.size * length)

    def command(self, c):
        return self.tape[c[0]][0][c[1]]

    def _delta(self, j):
        return int(j == 0) - int(j == self.returns)

    def _score(self, h, p, j, t, seen):
        return int(j == t == 0 and seen != self.tape[h][1][p+1])

    def react(self, c, seen):
        h, p, j, t, e = c
        e += self._score(h, p, j, t, seen)
        p += 1
        if p == len(self.tape[h][0]):
            p = 0
            t = (t + self._delta(j)) % self.size
            if seen is None:
                j = (j+1) % (2*self.returns)
                if j == 0:
                    e += int(t != 0)
                    h = (h+1) % len(self.tape)
        return h, p, j, t, e % self.modulus

    def undo_reaction(self, c, seen):
        h, p, j, t, e = c
        if p == 0:
            if seen is None:
                if j == 0:
                    h = (h-1) % len(self.tape)
                    e -= int(t != 0)
                j = (j-1) % (2*self.returns)
            t = (t - self._delta(j)) % self.size
            p = len(self.tape[h][0])
        p -= 1
        e -= self._score(h, p, j, t, seen)
        return h, p, j, t, e % self.modulus

    def step(self, reader, pair):
        x, c = pair
        y = reader.tables[self.command(c)][x]
        return y, self.react(c, reader.labels[y])

    def back(self, reader, pair):
        """For verification only. The forward experiment never calls this."""
        y, c = pair
        prev = self.undo_reaction(c, reader.labels[y])
        return reader.tables[self.command(prev)].index(y), prev

    def verdict(self, c, seen):
        """Inspect after each input. Both the first and the final state can be blank."""
        if c[:3] == (0, 0, 0) and seen is None:
            return c[3:] == (0, 0)
        return None


def run(reader, control):
    """One pass through a closed machine. The deadline only catches implementation bugs."""
    if len(reader.labels) > control.size:
        raise ValueError("recorder exceeds the controller's state bound")
    if reader.labels[0] is not None:
        raise ValueError("need an initially blank recorder")
    if any(a not in reader.tables for w, _ in control.tape for a in w):
        raise ValueError("recorder lacks an input used by the controller")
    pair = (0, control.start)
    for n in range(1, control.deadline+1):
        pair = control.step(reader, pair)
        x, c = pair
        decision = control.verdict(c, reader.labels[x])
        if decision is not None:
            return decision, n, pair
    raise AssertionError("missed the finite return bound")
