"""Read three copies on a finite window of the infinite XOR line.

The forward simulator discards its left boundary at each step. The inverse
reader discards its right boundary. No update borrows a value from a ring.
"""
from itertools import product


def evolve(initial, ticks, fault=None):
    """fault = (time, site), site coordinates start at -ticks on the left."""
    cells = list(initial)
    if type(ticks) is not int or ticks < 0 or len(cells) <= ticks:
        raise ValueError("the initial window must cover the forward cone")
    if fault is not None:
        time, site = fault
        if (type(time) is not int or type(site) is not int or not 0 <= time <= ticks
                or not time - ticks <= site < len(cells) - ticks):
            raise ValueError("fault outside the computed region")
    for time in range(ticks + 1):
        if time:
            cells = [(right[1], left[0] ^ left[1])
                     for left, right in zip(cells, cells[1:])]
        if fault is not None and time == fault[0]:
            index = fault[1] + ticks - time
            a, b = cells[index]
            cells[index] = (a, b ^ 1)
    return tuple(cells)


def rewind(endpoint, ticks):
    """Recover first cells with complete inverse cones in the given window."""
    cells = tuple(endpoint)
    if type(ticks) is not int or ticks < 0 or len(cells) <= ticks:
        raise ValueError("the endpoint window must cover the inverse cone")
    for _ in range(ticks):
        cells = tuple((left[0] ^ right[1], left[0])
                      for left, right in zip(cells, cells[1:]))
    return tuple(a for a, _ in cells)


def decode(endpoint, ticks):
    """Return one block of t+1 symbols from the endpoint alone."""
    row = rewind(endpoint, ticks)
    w = ticks + 1
    if len(row) < 3 * w:
        raise ValueError("need three complete copies")
    return tuple(int(row[k] + row[k+w] + row[k+2*w] >= 2) for k in range(w))


def compare(ticks):
    """Replay all blocks and single faults in a small causal region.

    The two layouts use equal numbers of cells and the same background.
    The counts are for this finite collection, without a noise distribution.
    """
    if type(ticks) is not int or not 0 <= ticks <= 6:
        raise ValueError("exhaustive comparison uses 0..6 ticks")
    w = ticks + 1
    sites = range(-ticks, 3*w + ticks)
    faults = [None] + [(time, site) for time in range(ticks + 1)
                       for site in range(time - ticks, sites.stop)]
    tried = spaced = adjacent = 0
    for message in product((0, 1), repeat=w):
        def prep(index):
            return [(message[index(j)] if 0 <= j < 3*w else int(j % 3 == 1),
                     int(j % 5 < 2)) for j in sites]

        wide = prep(lambda j: j % w)
        close = prep(lambda j: j // 3)
        for fault in faults:
            tried += 1
            spaced += decode(evolve(wide, ticks, fault), ticks) != message
            row = rewind(evolve(close, ticks, fault), ticks)
            vote = tuple(int(sum(row[j:j+3]) >= 2) for j in range(0, 3*w, 3))
            adjacent += vote != message
    return {"ticks": ticks, "runs_per_layout": tried,
            "interleaved_failures": spaced, "adjacent_failures": adjacent}


if __name__ == "__main__":
    for delay in range(7):
        print(compare(delay))
