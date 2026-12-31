"""Feedback version of the five-wire relay. Run from the repository root."""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations

from check_five_wire_relay import (A, BATCH, BITS, C, GAP, H, P, SYM,
                                   catalogue, neighbourhoods, scores)

UNIT = 10**9


def quotient(rows):
    # Permute the four input positions. Keep sign and zero/one addresses.
    relabel = [[1 << sum(1 << pm[j] for j in BITS if x & (1 << j))
                for x in A] for pm in permutations(BITS)]
    index, reps = {}, []
    for f in rows:
        if f in index:
            continue
        i = len(reps)
        reps.append(f)
        for action in relabel:
            g = sum(action[x] for x in A if f >> x & 1)
            assert g not in index or index[g] == i
            assert rows[f] == rows[g] and gate(f) == gate(g)
            index[g] = i
    assert set(index) == set(rows) and len(reps) == 730
    return reps, index


def gate(f):
    return Counter(x.bit_count() + ((f >> x) & 1) for x in A)


def graph(rows, tables, reps, index):
    targets, actions = {}, []
    for i, f in enumerate(reps):
        if rows[f] == C and f >> 15 == 0:
            targets[i] = 'tap'
        if rows[f] == P and f & 1:
            targets[i] = 'parity'
        controls = gate(f)
        # The 56 like-colour pairs are holds. Each unlike pair occurs once.
        links = Counter(index[f ^ (1 << x) ^ (1 << y)]
                        for x in A for y in A if (f >> x) & 1 and not (f >> y) & 1)
        assert sum(links.values()) == 64
        options = []
        for j, n in links.items():
            if j == i:
                assert i not in targets
                continue
            p, q = rows[f], rows[reps[j]]
            lo = n*sum(m for k, m in controls.items() if tables[k][q]-tables[k][p] >= GAP)
            hi = n*sum(m for k, m in controls.items() if tables[k][q]-tables[k][p] > -GAP)
            assert 0 <= lo <= hi and (not hi or i not in targets)
            if hi:
                options.append((j, lo, hi))
        actions.append(options)
    assert len(targets) == 2
    assert Counter(targets[i] for i in index.values() if i in targets) == {
        'tap': 4, 'parity': 1}
    return targets, actions


def bound(targets, actions, kind):
    values = [UNIT*int(i in targets and kind in ('either', targets[i]))
              for i in range(len(actions))]
    for _ in range(500):
        old = values
        values = [
            v + sum((lo if old[j] >= v else hi)*(old[j]-v) for j, lo, hi in links)//1920
            for v, links in zip(old, actions)]
        assert all(a <= b <= UNIT for a, b in zip(old, values))
    return values


def cut(rows, tables):
    # A fair independent fifth bit restores both extreme words.
    types = neighbourhoods(rows)
    for target, j, count in [(P, 0, 32), (C, 5, 24)]:
        for hist in types[target]:
            assert sum(n for q, n in hist if tables[j][q]-tables[j][target] >= GAP) >= count
    err = Q(1, 2**90) + Q(BATCH, 2**128)
    assert Q(159, 160)**4096 + 4096*err < Q(1, 10**11)
    fan = 512 * 500
    risk = (Q(189, 200)**512 + (fan+H)*err + H*Q(1, 2**96)
            + 16*H*Q(113, 120)**1024)
    assert risk < Q(3, 10**13)
    print('joint failure bound', float(risk), 'cut survival bound',
          float(Q(159, 160)**4096 + 4096*err))


def main():
    rows = catalogue()
    tables = scores(rows)
    reps, index = quotient(rows)
    targets, actions = graph(rows, tables, reps, index)
    print(len(rows), 'balanced rows,', len(reps), 'orbits,', len(targets), 'target orbits')
    for kind, threshold, global_floor in [
            ('either', 0, 55000000), ('tap', 23500000, 0), ('parity', 34000000, 0)]:
        v = bound(targets, actions, kind)
        fixed = v[index[SYM[1]]]
        average = Q(sum(v[i] for i in index.values()), len(rows)*UNIT)
        print(kind, 'minimum', min(v), 'fixed', fixed, 'in billionths, uniform', average)
        assert min(v) >= global_floor and fixed > threshold + 1
        if kind == 'tap':
            assert average > Q(70, 1000)
        if kind == 'parity':
            assert average > Q(39, 1000)
    cut(rows, tables)


if __name__ == '__main__':
    main()
