"""Cyclic arrivals of changed views. The reader receives no timestamps."""

from atlas.wire_clock import _checked


def arrivals(samples, k):
    """Read k consecutive bits at each shift, keeping only changed views.

    Use the cyclic predecessor even at position zero. A sample from the
    middle of an unchanging plateau would give the reader a false origin.
    """
    word, _ = _checked(samples)
    if not 1 <= k <= len(word):
        raise ValueError("view must fit in one two-lap cycle")
    doubled = word + word
    views = [doubled[t:t+k] for t in range(len(word))]
    return tuple(v for i, v in enumerate(views) if v != views[i-1])


def horizon(n, k):
    """Worst-case number of consecutive arrivals for aligned recovery."""
    if n < 2 or not n <= k <= 2*n:
        raise ValueError("need N >= 2 and N <= width <= 2N")
    return max(1, 2*(2*n-k))


def recover_cycle(n, records):
    """Recover two laps starting at the first registered arrival.

    Input is a finite sequence of consecutive ordered views of known
    orientation. Later arrivals, if supplied, are checked for consistency.
    """
    views = tuple(tuple(v) for v in records)
    if not views:
        raise ValueError("a changing record is required")
    k = len(views[0])
    if len(views) < horizon(n, k):
        raise ValueError("too few arrivals for guaranteed recovery")
    if any(len(v) != k or any(x not in (0, 1) for x in v) for v in views):
        raise ValueError("each view must have the same width and contain bits")

    missing = 2*n-k
    marker = next((i for i in range(missing) if all(views[i])), None)
    if marker is None:
        # Each of these shifts advanced exactly one place.
        word = views[0] + tuple(v[-1] for v in views[1:missing+1])
    else:
        # Begin at the LAST full view. Its successor brings in a zero,
        # which forces every remaining shift used here to be visible.
        tail = tuple(v[-1] for v in views[marker+1:marker+missing+1])
        if tail[0] != 0:
            raise ValueError("a full view must exit with a vacancy")
        last_full = views[marker] + tail
        silence = tail[::-1].index(0)
        # Back up over the hidden repeats and the pre-marker arrivals.
        start = -(silence+marker)
        word = last_full[start:] + last_full[:start]

    expected = arrivals(word, k)
    if (not expected or word[:k] == (word[-1],) + word[:k-1] or
            any(v != expected[i % len(expected)] for i, v in enumerate(views))):
        raise ValueError("inconsistent sequence of arrivals")
    return word


def flag_step(n, k, armed, row):
    """Process one row and return (next flag, optional wait).

    n and k are fixed geometry. The event source supplies the current
    k-bit row. Only the flag is passed on to the next call. The caller
    supplies consecutive legal arrivals. Raw updates also work with
    the startup convention in wire_reversible.raw_step.
    """
    if not isinstance(n, int) or not isinstance(k, int) or not 2 <= n <= k <= 2*n-2:
        raise ValueError("need N >= 2 and N <= width <= 2N-2")
    if not isinstance(armed, bool):
        raise ValueError("the flag is a Boolean")
    if len(row) != k or any(b not in (0, 1) for b in row):
        raise ValueError("expected a row of k bits")
    if all(row):
        return True, None
    if armed and not row[2*k-2*n]:
        # The vacancy which ended the full row is now at the trigger.
        # At least this one zero exists, even if every bit after it is 1.
        wait = next(i for i, b in enumerate(reversed(row)) if not b)
        return False, wait
    return armed, None


def wait_reports(n, k, records):
    """One result per arrival. None means no report. Zero is a report."""
    armed = False
    for row in records:
        armed, value = flag_step(n, k, armed, row)
        yield value
