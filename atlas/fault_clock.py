"""One sign per tick. The schedule and the six-state reader are separate."""
from fractions import Fraction as F

MORE, PANEL, TRIAL, STAGE = range(4)
LIVE, DEAD, HIT = range(3)
INITIAL = (False, HIT)


def trials(j):
    if j < 1:
        raise ValueError("positive stage required")
    return j*j*(3*2**(j-1))**j


def stage(j):
    """All non-MORE cues open a fresh panel before the sign is read."""
    for t in range(trials(j)):
        for k in range(j):
            yield PANEL if k else (TRIAL if t else STAGE)
            for _ in range(j-1):
                yield MORE


def tick(state, cue, minus):
    """At STAGE publish the previous result, then consume the new sign."""
    display, work = state
    if cue == STAGE:
        display, work = work == DEAD, LIVE
    elif cue == TRIAL and work == LIVE:
        work = HIT
    elif cue == TRIAL and work == DEAD:
        work = LIVE
    if work == LIVE and not minus:
        work = DEAD
    return display, work


def expected_hits(law, j):
    p = sum(w*((1-z)/2)**j for w, z in law)
    return trials(j)*F(p)**j
