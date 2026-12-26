"""First possible change of display in the six-state clock reader."""
from collections import deque
from fractions import Fraction as F
from itertools import product
from atlas.fault_clock import LIVE, DEAD, HIT, tick, STAGE, trials

STATES = tuple(product((False, True), (LIVE, DEAD, HIT)))


def periodic_waits(word):
    """Shortest readings to success on each phase and state. None means unreachable."""
    if not word:
        raise ValueError("nonempty period required")
    reverse = {(i, s): [] for i in range(len(word)) for s in STATES}
    for i, s in reverse:
        for minus in (False, True):
            end = (i+1) % len(word), tick(s, word[i], minus)
            reverse[end].append((i, s))
    dist = {v: (0 if v[1][0] else None) for v in reverse}
    queue = deque(v for v in reverse if dist[v] == 0)
    while queue:
        v = queue.popleft()
        for u in reverse[v]:
            if dist[u] is None:
                dist[u] = dist[v]+1
                queue.append(u)
    return dist


def late_probability(word, horizon, time=0):
    """Uniform starting phase. Infinite waits are excluded."""
    waits = periodic_waits(word)
    return F(sum(any((w := waits[(i+time) % len(word), s]) is not None
                     and w > horizon for s in STATES) for i in range(len(word))),
             len(word))


def growing_wait(j, offset):
    """First possible success from (False,HIT) before reading offset of stage j."""
    length = j*j*trials(j)
    if not 0 <= offset < length:
        raise ValueError("offset outside stage")
    if offset == 0:
        return length+1
    return length-offset+(j+1)**2*trials(j+1)+1
