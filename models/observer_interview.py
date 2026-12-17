"""Toy interview models: a mute threshold oracle and a one-use channel."""
from dataclasses import dataclass
from fractions import Fraction


@dataclass(frozen=True)
class Hidden:
    """Hidden threshold x in 0..n-1. A prompt t in 1..n-1 answers True when
    x >= t; False is recorded silence. Asking never mutates the threshold."""

    n: int
    x: int

    def ask(self, t):
        if not 0 <= self.x < self.n or not 1 <= t < self.n:
            raise ValueError("threshold or prompt out of range")
        return self.x >= t


def rounds(n):
    """Worst-case prompts for binary identification: ceil(log2 n)."""
    if type(n) is not int or n < 1:
        raise ValueError("positive integer size required")
    return (n - 1).bit_length()


def fixed_schedule(n):
    """Non-adaptive schedule: per level, the thresholds halving every cell."""
    if type(n) is not int or n < 1:
        raise ValueError("positive integer size required")
    cells, levels = [(0, n - 1)], []
    while any(lo < hi for lo, hi in cells):
        cuts, nxt = [], []
        for lo, hi in cells:
            if lo < hi:
                mid = (lo + hi) // 2
                cuts.append(mid + 1)
                nxt += [(lo, mid), (mid + 1, hi)]
            else:
                nxt.append((lo, hi))
        levels.append(tuple(cuts))
        cells = nxt
    return levels


def identify(n, respond):
    """Adaptive search: one prompt per level through `respond`. Returns (x,
    trace) with (t, answer) pairs in order; False is silence."""
    if type(n) is not int or n < 1:
        raise ValueError("positive integer size required")
    lo, hi, trace = 0, n - 1, []
    while lo < hi:
        mid = (lo + hi) // 2
        answer = respond(mid + 1)
        if type(answer) is not bool:
            raise ValueError("missing reading is not a recorded silence")
        trace.append((mid + 1, answer))
        lo, hi = (mid + 1, hi) if answer else (lo, mid)
    return lo, tuple(trace)


def one_use(context, action, hidden):
    """One-use channel: a matching action reveals the hidden fair bit; a wrong
    action emits silence (None)."""
    return hidden if action == context else None


def channel_success(strategy, guess):
    """Share of (context, hidden) outcomes ending on the right bit, `guess`
    being the blind reply after silence."""
    wins = 0
    for c in (0, 1):
        for h in (0, 1):
            seen = one_use(c, strategy(c), h)
            wins += seen == h or (seen is None and guess == h)
    return Fraction(wins, 4)
