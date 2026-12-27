"""Autonomous area processor. Only load and the optional dial accept inputs."""

from math import factorial, perm

from atlas.area_program import moves, programs, step


def cycle(p, x):
    """Current value followed by its distinct successors up to first return."""
    out = [x]
    while p[out[-1]] != x:
        out.append(p[out[-1]])
    return tuple(out)


def restrict(p, x):
    """The canonical replay program fixes all values outside the visited cycle."""
    orbit = set(cycle(p, x))
    return tuple(y if i in orbit else i for i, y in enumerate(p))


def counts(k, length):
    return (length*sum(perm(k, r) for r in range(1, k+1)),
            length*k*factorial(k))


def period(bits):
    """Shortest positive shift preserving a nonempty circular record."""
    return (bits+bits).index(bits, 1)


class Controller:
    """The static table of routes is shared by all launches.

    A state is (phase, program, area device). During a run only the valid
    phase-dependent slice of the area device can occur. A passive launch
    chooses a canonical program based on the requested orbit.
    """

    def __init__(self, k, marker=True):
        if not 2 <= k <= 8:
            raise ValueError("exhaustive compiler supports 2 through 8 values")
        self.k = k
        table = programs(k)
        self.frames = max(map(len, table.values()))
        self.table = {p: w.ljust(self.frames, ".") for p, w in table.items()}
        self.slots = {c: tuple(moves(c, 3)) for c in "AB."}
        self.width = len(self.slots["."])
        self.marker = ((1, "E"), (1, "W")) if marker else ()
        self.length = self.width*self.frames+len(self.marker)

    def load(self, p, x, passive=False):
        if p not in self.table or x not in range(self.k):
            raise ValueError("invalid program or register")
        return 0, restrict(p, x) if passive else p, (0, 0, 0, x)

    def move(self, p, phase):
        slot, offset = divmod(phase, self.width)
        if slot == self.frames:
            return self.marker[offset]
        return self.slots[self.table[p][slot]][offset]

    def tick(self, state):
        t, p, device = state
        return (t+1) % self.length, p, step(device, self.move(p, t), 3, self.k)

    def back(self, state):
        t, p, device = state
        t = (t-1) % self.length
        i, c = self.move(p, t)
        inverse = {"E": "W", "N": "S", "W": "E", "S": "N"}[c]
        return t, p, step(device, (i, inverse), 3, self.k)

    def dial(self, state):
        t, p, (x, y, z, j) = state
        if t != 0:
            raise ValueError("dial is available at a lap boundary")
        return 0, p, (x, y, z, (j+1) % self.k)

    def lap(self, state):
        bits = []
        for _ in range(self.length):
            state = self.tick(state)
            bits.append("1" if state[-1][2] == 0 else "0")
        return state, "".join(bits)
