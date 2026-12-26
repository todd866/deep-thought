"""Run the repair audit using the device's flag as the controller's clock."""

from dataclasses import dataclass

from atlas.repair_probes import device, plan


@dataclass(frozen=True)
class Controller:
    """Only q is mutable memory. The pulse mask is a fixed part of the law."""

    size: int
    pulses: frozenset[int]
    target: int

    def step(self, gate, joint):
        x, q = joint
        y = gate[x[0] ^ (q in self.pulses), x[1]]
        return y, (q + (not y[0])) % self.size

    def back(self, inverse_gate, joint):
        y, r = joint
        q = (r - (not y[0])) % self.size
        bit, h = inverse_gate[y]
        return (bit ^ (q in self.pulses), h), q

    def signal(self, flag, q):
        """Read after each transition, stopping at the first non-None result."""
        if flag:
            return False if q in self.pulses else None
        return True if q == self.target else None


def compile_trace(flags, probes, *, initial_quiet=False):
    """Flags include the initial reading. Probes are zero-based input indices."""
    if len(flags) < 2 or flags[0] or flags[-1]:
        raise ValueError("need a nonempty run with clear endpoints")
    probes = frozenset(probes)
    if any(type(i) is not int or not 0 <= i < len(flags) - 1 for i in probes):
        raise ValueError("probe outside the run")
    k = 0
    mask = set()
    for i, post in enumerate(flags[1:]):
        if i in probes:
            if flags[i] or post:
                raise ValueError("a passing probe requires two adjacent clear readings")
            mask.add(k)
        k += not post
    size = k + int(initial_quiet)
    return Controller(size, frozenset(mask), k % size)


def reference(n, period):
    """Use the healthy clock and the old timed audit only at construction."""
    blank, gate = device(n, period, 0)
    flags = [blank[0]]
    probes = set()
    x = blank
    for before, after in plan(n, period):
        for j in range(before + 1 + after):
            if j == before:
                probes.add(len(flags) - 1)
            x = gate[x[0] ^ (j == before), x[1]]
            flags.append(x[0])
        if x != blank:
            raise ValueError("reference did not close")
    return flags, probes
