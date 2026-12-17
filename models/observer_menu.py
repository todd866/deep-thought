"""Exact worst-case detection count on [1,R] for uniformly selected clock ticks."""
from collections import defaultdict
from fractions import Fraction as F

TICKS = (852, 163, 1005, 181, 838, 278, 210, 887, 423, 421, 998, 110, 160, 13,
         25, 663, 118, 149, 162, 248, 893, 830, 551, 446, 847, 611, 995, 719,
         984, 516, 23, 679)


def minimum(ticks=TICKS, denominator=1024, ratio=256):
    """Return the guaranteed count and an attaining normalized frequency.

    A slot succeeds exactly in open intervals n+1/6 < frequency*time < n+5/6.
    Include both band endpoints. At coincident exits and entries neither
    endpoint counts. Between events coverage is constant and cannot be lower.
    """
    if ratio < 1 or denominator <= 0:
        raise ValueError("invalid band or clock")
    events = defaultdict(lambda: [0, 0])
    events[F(1)]
    events[F(ratio)]
    for tick in ticks:
        if tick < 0:
            raise ValueError("negative clock tick")
        if not tick:
            continue
        for n in range(int(ratio*tick // denominator) + 1):
            for index, edge in enumerate((1, 5)):
                x = F((6*n + edge)*denominator, 6*tick)
                if x <= ratio:
                    events[x][index] += 1
    count = 0
    best = None
    for x, (starts, ends) in sorted(events.items()):
        count -= ends
        if x >= 1 and (best is None or count < best[0]):
            best = count, x
        count += starts
    return best


FREE_TICKS = (27, 49, 66, 96, 149, 168, 208, 234, 284, 315, 320, 359, 388,
              425, 450, 503, 521, 571, 584, 610, 659, 695, 706, 758, 781,
              815, 838, 886, 922, 937, 975, 1002)
SIX_TICKS = (0, 1, 38, 65, 78, 86)  # denominator 257


def unknown_phase(ticks=TICKS, denominator=1024, ratio=256):
    """Worst success count, frequency and phase in units of π.

    Slide a closed failure arc of width 1/3 until its left endpoint is a
    sample. For each such anchor sweep frequency, including simultaneous
    starts and ends at a tie. All relative phases are in turns modulo one.
    """
    if not ticks or denominator <= 0 or ratio < 1:
        raise ValueError("empty menu or invalid clock/band")
    worst = 0
    for anchor in set(ticks):
        events = defaultdict(lambda: [0, 0])
        events[F(1)]
        count = 0
        for tick in ticks:
            d = tick - anchor
            if not d:
                count += 1
                continue
            # For negative d use [-1/3,0] instead of [0,1/3].
            shift = int(d < 0)
            step = 3 * abs(d)
            for n in range(int(ratio * abs(d) // denominator) + 2):
                start = F((3*n - shift)*denominator, step)
                end = F((3*n + 1 - shift)*denominator, step)
                if end < 1 or start > ratio:
                    continue
                events[max(F(1), start)][0] += 1
                if end <= ratio:
                    events[end][1] += 1
        for x, (starts, ends) in sorted(events.items()):
            count += starts
            if count > worst:
                worst = count
                witness = x, (-F(1, 6) - x*anchor/denominator) % 1
            count -= ends
    return len(ticks) - worst, *witness


if __name__ == "__main__":
    print("Original, known phase", minimum())
    for ticks in (TICKS, FREE_TICKS):
        print("Unknown phase", len(ticks), unknown_phase(ticks))
    print("Unknown phase, six samples", unknown_phase(SIX_TICKS, 257))
