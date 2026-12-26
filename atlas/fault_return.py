"""External timestamp decoder for the sparse learning schedule."""
from atlas.fault_clock import STAGE, trials


def decode(cues):
    """Consume up to two stage starts. Return origin tick and symbols used."""
    first = None
    for i, cue in enumerate(cues):
        if cue != STAGE:
            continue
        if first is None:
            first = i
            continue
        gap = i-first
        start = 0
        j = 1
        while (length := j*j*trials(j)) < gap:
            start += length
            j += 1
        if length != gap or start < first or (first and first >= (j-1)**2*trials(j-1)):
            raise ValueError("inconsistent stage boundaries")
        return start-first, i+1
    raise ValueError("two stage starts required")
