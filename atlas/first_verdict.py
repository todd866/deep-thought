"""First-answer memory driven by a stream. None denotes silence or blank."""

from collections import deque
from dataclasses import dataclass
from itertools import repeat


@dataclass(frozen=True)
class Recorder:
    """State zero is prepared. The output is a function of the state alone."""

    labels: tuple
    tables: dict

    def __post_init__(self):
        states = list(range(len(self.labels)))
        if not states or any(sorted(p) != states for p in self.tables.values()):
            raise ValueError("each input must act by a permutation")

    def run(self, word):
        q = 0
        yield self.labels[q]
        for c in word:
            q = self.tables[c][q]
            yield self.labels[q]


def wheel(budgets):
    """One cycle through the blank per verdict. Silence acts as identity."""
    if None in budgets or any(type(k) is not int or k <= 0 for k in budgets.values()):
        raise ValueError("positive integer budgets required, with None reserved")
    labels = [None]
    for a, k in budgets.items():
        labels.extend(repeat(a, k))
    base = tuple(range(len(labels)))
    tables = {None: base}
    start = 1
    for a, k in budgets.items():
        perm = list(base)
        perm[0] = start
        perm[start:start+k] = [*range(start+1, start+k), 0]
        tables[a] = tuple(perm)
        start += k
    return Recorder(tuple(labels), tables)


def trials(budgets):
    """Every prefix is inspected. Inserting at the end includes the pure run."""
    yield (None,), (None, None)
    for a, k in budgets.items():
        for c in (None, *budgets):
            if c != a:
                for j in range(1, k+1):
                    yield (a,)*j + (c,) + (a,)*(k-j), (None,) + (a,)*(k+1)


def passes(reader, budgets):
    return all(tuple(reader.run(word)) == expected for word, expected in trials(budgets))


def counterexample(reader, budgets):
    """Independent finite search of every admissible prefix, including silence loops."""
    start = (0, None, 0)
    queue = deque([(start, ())])
    visited = {start}
    while queue:
        (q, first, count), word = queue.popleft()
        if reader.labels[q] != first:
            return word
        for c in (None, *budgets):
            a = c if first is None else first
            n = count + int(a is not None and c == a)
            if a is not None and n > budgets[a]:
                continue
            nxt = (reader.tables[c][q], a, n)
            if nxt not in visited:
                visited.add(nxt)
                queue.append((nxt, word + (c,)))
    return None


def extra_state(k):
    """A second competing signal exposes the unused state at any positive budget."""
    base = wheel({False: k, True: k})
    z = len(base.labels)
    tables = {a: list(perm) + [z] for a, perm in base.tables.items()}
    # The true cycle now passes through the final false state and the spare.
    tables[True][2*k] = k
    tables[True][k] = z
    tables[True][z] = 0
    return Recorder(base.labels + (False,), {a: tuple(p) for a, p in tables.items()})


def audit_trace(n, period, profile, reader, steps):
    """Drive the recorder indefinitely after the audit, without a stop or reset."""
    from atlas.repair_observer import compile_trace, reference
    from atlas.repair_probes import device

    control = compile_trace(*reference(n, period))
    blank, gate = device(n, period, profile)
    pair, q = (blank, 0), 0
    for _ in range(steps):
        pair = control.step(gate, pair)
        signal = control.signal(pair[0][0], pair[1])
        q = reader.tables[signal][q]
        yield signal, reader.labels[q]
