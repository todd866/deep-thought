"""Raw wire sensing and a reversible extension of the one-bit reader.

Use the cycle's last k entries as the current ordered row. Indices before
that row are positions of additional taps, not more state in the latch.
"""
from atlas.wire_clock import _checked
from atlas.wire_events import flag_step


def _lag(n, k):
    if type(n) is not int or type(k) is not int or not 2 <= n <= k <= 2*n-2:
        raise ValueError("need N >= 2 and N <= k <= 2N-2")
    return 2*n-k


def _wire(samples, k):
    word, n = _checked(samples)
    if all(word):
        raise ValueError("a vacancy is required")
    return word, _lag(n, k)


def raw_step(n, k, armed, row):
    """Return the next flag, change bit and optional past wait.

    With a cold start, discard the very first change bit and the first
    2N-k optional outputs. No prior row is retained.
    """
    new, report = flag_step(n, k, armed, row)
    return new, not (armed and all(row)), report


def required_taps(n, k):
    """Smallest extra tap sets for change, wait and both outputs."""
    lag = _lag(n, k)
    change = frozenset({lag-1})
    wait = frozenset(range(lag)) - {k-n}
    return change, wait, change | wait


def _controls(masked, lag, k):
    """Act on just the selected bits. Missing bits are tied high."""
    row = masked[lag:]
    change = masked[lag-1:-1] != row
    wait = None
    if all(masked[:k]) and not masked[k]:
        wait = next(i for i, b in enumerate(reversed(row)) if not b)
    toggle = change if all(row) else wait is not None
    return change, wait, toggle


def history(samples, k):
    """Correct initial flag for this phase, computed from the wire."""
    word, lag = _wire(samples, k)
    return any(all(word[j:j+k]) for j in range(lag))


def sense(samples, k, taps):
    """Read a chosen set of extra positions. Sparse sets can give errors."""
    word, lag = _wire(samples, k)
    support = frozenset(taps)
    if any(type(j) is not int or not 0 <= j < lag for j in support):
        raise ValueError("an extra tap must lie before the current row")
    return _controls(tuple(word[i] if i in support else 1 for i in range(lag))
                     + word[lag:], lag, k)


def reversible_step(samples, k, bit, *, reverse=False):
    """Advance or invert on the whole product, including a mistuned flag."""
    word, _ = _wire(samples, k)
    if type(bit) is not bool:
        raise ValueError("the flag is a Boolean")
    if reverse:
        word = word[-1:]+word[:-1]
    taps = required_taps(len(word)//2, k)[2]
    toggle = sense(word, k, taps)[2]
    if not reverse:
        word = word[1:]+word[:1]
    return word, bit ^ toggle
