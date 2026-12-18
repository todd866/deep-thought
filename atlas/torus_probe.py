"""Common-suffix probes in multiple query modes and low-degree F2 persistence."""
from itertools import combinations
from atlas.behavior_loop import distances


def joint_distances(modes):
    """Each mode has the same states in the same order, across common probes."""
    tables = [distances(rows) for rows in modes]
    if not tables or any(len(d) != len(tables[0]) for d in tables):
        raise ValueError("need aligned state sets")
    return [[max(col) for col in zip(*rows)] for rows in zip(*tables)]


def _rank(columns):
    pivots = {}
    for col in columns:
        while col:
            j = col.bit_length()-1
            if j not in pivots:
                pivots[j] = col
                break
            col ^= pivots[j]
    return len(pivots)


def _complex(d, radius):
    higher = [{j for j in range(i+1, len(d)) if d[i][j] <= radius}
              for i in range(len(d))]
    levels = [{(i,):i for i in range(len(d))}]
    for _ in range(3):
        nxt = {}
        for face in levels[-1]:
            for v in set.intersection(*(higher[i] for i in face)):
                nxt[face+(v,)] = len(nxt)
        levels.append(nxt)
    return levels


def _boundaries(levels, k):
    for simplex in levels[k]:
        yield sum(1 << levels[k-1][face] for face in combinations(simplex,k))


def persistent_ranks(d, r, big):
    """Ranks of inclusion on H0,H1,H2 over F2. Include tetrahedra for H2."""
    if not 0 <= r <= big:
        raise ValueError("require ordered nonnegative thresholds")
    small, large = _complex(d,r), _complex(d,big)
    result = []
    for k in range(3):
        # Project large boundaries onto coordinates outside the small complex.
        mask = sum(1 << large[k][s] for s in small[k])
        drop = _rank(_boundaries(large,k+1)) - _rank(
            v & ~mask for v in _boundaries(large,k+1))
        result.append(len(small[k]) - (_rank(_boundaries(small,k)) if k else 0) - drop)
    return tuple(result)
