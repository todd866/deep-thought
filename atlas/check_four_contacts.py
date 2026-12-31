"""Exact local laws and integer certificate for the four-contact reader."""
from collections import Counter
from fractions import Fraction as Q
from math import comb
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from check_five_wire_relay import A, GAP, PROPOSE, SYM, catalogue, scores

FULL = 65535 ^ SYM[15]


def partition(rows):
    # Refine by all unlike neighbours, retaining multiplicities. No
    # symmetry of the history or independence of the wiring is assumed.
    neighbours = {f: [f ^ (1 << x) ^ (1 << y) for x, y in PROPOSE
                      if ((f >> x) ^ (f >> y)) & 1] for f in rows}
    assert all(len(v) == 64 for v in neighbours.values())
    base = {f: (p, (f & FULL).bit_count()) for f, p in rows.items()}

    def assign(keys):
        lookup = {}
        return {f: lookup.setdefault(key, len(lookup)) for f, key in keys.items()}

    group = assign(base)
    while True:
        counts = {f: tuple(sorted(Counter(group[g] for g in nbr).items()))
                  for f, nbr in neighbours.items()}
        new = assign({f: (group[f], counts[f]) for f in rows})
        if new == group:
            break
        group = new
    types = {}
    for f, i in group.items():
        label = (*base[f], counts[f])
        assert types.setdefault(i, label) == label
    assert [f for f in group if group[f] == group[FULL]] == [FULL]
    assert len(types) == 93
    print(len(rows), 'balanced rules,', len(types), 'classes')
    return list(types.values()), group


def weights(n, mode):
    # Probabilities in units of 1/64. Modes 0,1: closed, even/odd queue.
    # Mode 2: any incomplete contact set.
    if mode == 2:
        return [2*comb(5, j) for j in range(6)]
    out = [0]*6
    ones = n if mode == 0 else 8-n
    for j in range(mode, 5, 2):
        out[j] = comb(4, j)*(8-ones)
        out[j+1] = comb(4, j)*ones
    return out


def encode(types, goal, tables):
    lines = [f'{len(types)} {goal}']
    exits = []
    for i, (p, n, links) in enumerate(types):
        lines.append(str(len(links)))
        mass = [0, 0, 0]
        for g, count in links:
            q = types[g][0]
            delta = [t[q]-t[p] for t in tables]
            line = [g, count]
            for mode in range(3):
                mix = weights(n, mode)
                lo = sum(w for w, d in zip(mix, delta) if d >= GAP)
                hi = sum(w for w, d in zip(mix, delta) if d > -GAP)
                assert sum(mix) == 64 and 0 <= lo <= hi <= 64
                if i == goal and mode != 2:
                    assert hi == 0
                line.extend((lo, hi))
                mass[mode] += count*lo
            lines.append(' '.join(map(str, line)))
        exits.append(mass)
    assert Q(min(v[2] for v in exits), 64*120) == Q(1, 160)
    assert Q(min(sum(v[:2]) for i, v in enumerate(exits) if i != goal), 128*120) == Q(1, 160)
    return '\n'.join(lines)+'\n'


def mixer():
    def arm(mask, word):
        # One fair flip at each adjacent edge. Unused fair digits remain
        # on the tape. The support thus has mass 16*8 in every case.
        return Counter(((word & mask) | (u & (15 ^ mask))) ^ r ^ (r << 1)
                       for u in A for r in range(8))

    for mask in A:
        flips = [(mask ^ (1 << i)).bit_count() for i in range(4)]
        k = mask.bit_count()
        assert flips.count(k-1) == k and flips.count(k+1) == 4-k
        for w in A:
            counts = arm(mask, w)
            if mask != 15:
                assert counts == {x: 8 for x in A}
            else:
                assert counts == {x: 16 for x in A if (x ^ w).bit_count() % 2 == 0}
    # At a uniform queue and fixed inverted parity, each deletion of one
    # control hides the distinction between the connected and open laws.
    words = [a | (1-((a.bit_count()) % 2)) << 4 for a in A]
    for i in range(5):
        assert len({x & ~(1 << i) for x in words}) == 16


def direct_counts(f, mode):
    # Enumerate the two mixed words or the independent fifth coin.
    if mode == 2:
        trials = [x.bit_count()+b for x in A for b in (0, 1)] * 2
    else:
        side = [x for x in A if x.bit_count() % 2 == mode]
        trials = [x.bit_count() + ((f >> y) & 1) for x in side for y in side]
    return [trials.count(j) for j in range(6)]


def replay(rows, group, tables, before, after):
    # Independent backup on one representative of every class, without
    # using the compressed transition counts or the lo/hi policy encoding.
    reps = {g: f for f, g in group.items()}
    masks = (0, 2, 5, 14, 15)
    flags = [1, 2, 4, 8]
    for a, f in reps.items():
        here = before[a]
        for w in A:
            for k, mask in enumerate(masks):
                mode = w.bit_count() % 2 if mask == 15 else 2
                law = direct_counts(f, mode)
                old = 4*here[16*k+w]
                total = 0
                for i, j in PROPOSE:
                    b = (f >> i) & 1
                    if b == ((f >> j) & 1):
                        total += 256*here[16*k+(2*w+b) % 16]
                    else:
                        g = f ^ (1 << i) ^ (1 << j)
                        to = before[group[g]]
                        new = sum(to[16*(mask ^ bit).bit_count()+w] for bit in flags)
                        for mass, verdict in zip(law, tables[rows[f], rows[g]]):
                            selected = old if verdict < 0 else new if verdict > 0 else min(old, new)
                            total += mass*selected
                assert after[a][16*k+w] == total//(120*256)


def results(output, rows, types, group, tables):
    snapshots = {0: [[0]*80 for _ in types]}
    snapshots[0][group[FULL]][64:] = [10**12]*16
    for line in output.splitlines():
        t, g, *values = map(int, line.split())
        row = snapshots.setdefault(t, [])
        assert len(row) == g and len(values) == 80 and all(0 <= x <= 10**12 for x in values)
        row.append(values)
    assert set(snapshots) == {0, 1, 2, 999, 1000}
    assert all(len(b) == 93 for b in snapshots.values())
    expected = {(p, q): [int(t[q]-t[p] >= GAP) - int(t[q]-t[p] <= -GAP)
                         for t in tables] for p in set(rows.values()) for q in set(rows.values())}
    for t in (1, 2, 1000):
        replay(rows, group, expected, snapshots[t-1], snapshots[t])
    worst = min(min(r) for r in snapshots[1000])
    empty = min(min(r[:16]) for r in snapshots[1000])
    assert (worst, empty) == (152132571, 153722496)
    assert 7000*worst > 10**12
    print('1,000-step lower numerators, arbitrary start and zero contacts:', worst, empty)


def open_bounds(data, steps, unit=10**9):
    # Expected number of output-table changes in the disconnected device.
    items = iter(data.splitlines())
    n, _ = map(int, next(items).split())
    rows = [[tuple(map(int, next(items).split())) for _ in range(int(next(items)))] for _ in range(n)]
    low, high = [0]*n, [0]*n
    for t in range(steps):
        L, U = [], []
        for i, line in enumerate(rows):
            a, b = low[i], high[i]
            x, y = 0, 0
            for g, count, *unused, lo, hi in line:
                rise, fall = low[g]+unit-a, high[g]+unit-b
                x += count*(lo if rise >= 0 else hi)*rise
                y += count*(hi if fall >= 0 else lo)*fall
            L.append(a+x//7680)
            U.append(b-((-y)//7680))
        low, high = L, U
    return min(low),max(high)


def main():
    mixer()
    rows = catalogue()
    types, group = partition(rows)
    tables = scores(rows)
    data = encode(types, group[FULL], tables)
    bounds = open_bounds(data, 2000)
    assert bounds == (39671746953, 201725579889)
    print('Disconnected reward numerators for 2,000 steps:', *bounds)
    with TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/'bridge')
        run(['c++', '-std=c++17', '-O3', str(Path(__file__).with_suffix('.cpp')),
             '-o', exe], check=True)
        out = run([exe], check=True, text=True, input=data, capture_output=True)
        results(out.stdout, rows, types, group, tables)


if __name__ == '__main__':
    main()
