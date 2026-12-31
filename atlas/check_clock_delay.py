"""Certify feedback delays. Run python3 -B atlas/check_clock_delay.py."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from check_five_wire_relay import (A, GAP, PROPOSE, SYM, catalogue, scores)


def encode(rows, tables):
    profiles = sorted(set(rows.values()))
    assert len(profiles) == 37
    lines = []
    for p in profiles:
        for q in profiles:
            delta = [t[q]-t[p] for t in tables]
            lines.append(' '.join(str(int(y >= GAP) - int(y <= -GAP)) for y in delta))
    lines.extend(f"{f} {profiles.index(p)}" for f, p in rows.items())
    return '\n'.join(lines)+'\n'


def exits(rows, tables):
    profiles = set(rows.values())
    gain = {(p, q): tuple(int(t[q]-t[p] >= GAP) for t in tables)
            for p in profiles for q in profiles}
    by_delay = [{} for _ in range(5)]
    # Stationary possible exposure with the output held fixed. This is
    # a device for proving escape probabilities, not a mixing assumption.
    for f, p in rows.items():
        jumps = [gain[p, rows[f ^ (1<<x) ^ (1<<y)]] for x, y in PROPOSE
                 if ((f >> x) ^ (f >> y)) & 1]
        rates = list(map(sum, zip(*jumps)))
        assert len(jumps) == 64
        for d in range(5):
            by_delay[d][f] = sum(rates[(w & 15).bit_count() + ((f >> (w >> d)) & 1)]
                                 for w in range(16 << d))
    for d, values in enumerate(by_delay):
        protected = {65535 ^ SYM[1 << i] for i in range(4-d)}
        if d == 0:
            protected.add(65535 ^ SYM[15])
        assert {f for f in rows if not values[f]} == protected
        for f in protected:
            for w in range(16 << d):
                t = tables[(w & 15).bit_count() + ((f >> (w >> d)) & 1)]
                assert all(t[rows[f ^ (1 << x) ^ (1 << y)]] - t[rows[f]] <= -GAP
                           for x, y in PROPOSE if ((f >> x) ^ (f >> y)) & 1)
        least = min(v for v in values.values() if v)
        assert Q(least, 120*(16 << d)) == Q(1, 160 if d else 80)
        print('delay', d, 'protected', len(protected), 'smallest exposure', Q(least, 120*(16 << d)))


def exchange(q, pair, reverse=False):
    # Work in output addresses under the post-comparison wiring.
    x, y = pair
    if x//8 != y//8:
        return q, pair
    colour = x//8
    if reverse:
        q, out = (q >> 1) | (colour << 7), q & 1
    else:
        q, out = (2*q % 256) | colour, q >> 7
    return q, (8*out + x % 8, 8*out + y % 8)


def physical_checks():
    labels = {(q, pair) for q in range(256) for pair in PROPOSE}
    forward = {s: exchange(*s) for s in labels}
    assert set(forward.values()) == labels
    assert all(exchange(*v, reverse=True) == k for k, v in forward.items())
    # Two commuting transpositions (one repeated three times).
    observed = []
    for events in [(1, 0, 0, 0), (0, 0, 0, 1)]:
        # First output bit is the complement of the last input bit.
        pi = [(x//2) + 8*(1 - x % 2) for x in A]
        q = 0
        for b in events:
            i, j = 1-b, 3-b
            pi[i], pi[j] = pi[j], pi[i]
            q, _ = exchange(q, tuple(sorted((pi[i], pi[j]))))
        j = (q & 15).bit_count() + pi[(q >> 3) & 15]//8
        observed.append((pi, j))
    assert observed[0][0] == observed[1][0]
    assert [v for _, v in observed] == [1, 2]
    refresh = sum(comb(20, k)*Q(7, 15)**k*Q(8, 15)**(20-k) for k in range(8, 21))
    assert refresh > Q(3, 4)
    assert Q(11, 15)**200 < Q(1, 10**26)
    print('All 30,720 label exchanges and inverses, order witness and refresh checked')


def direct(rows, tables, delay, target, f, q, steps):
    # Enumerate the 120 physical proposals individually. Represent the queue
    # as a tuple of bits, newest first, independently of the C++ transitions.
    if not steps:
        tap = any(f == (65535 ^ SYM[1 << i]) for i in range(4-delay))
        parity = delay == 0 and f == (65535 ^ SYM[15])
        return 30_000_000 * int((tap or parity, tap, parity)[target])
    x = sum(q[delay+i] << i for i in range(4))
    score = tables[sum(q[:4]) + ((f >> x) & 1)]

    def child(g, w):
        return direct(rows, tables, delay, target, g, w, steps-1)

    total, hold = 0, child(f, q)
    for i, j in PROPOSE:
        b = (f >> i) & 1
        if b == ((f >> j) & 1):
            total += child(f, (b,)+q[:-1])
        else:
            g = f ^ (1 << i) ^ (1 << j)
            gain = score[rows[g]]-score[rows[f]]
            change = child(g, q)
            total += change if gain >= GAP else hold if gain <= -GAP else min(change, hold)
    return total//120


def check_entries(rows, tables, output):
    found, audit = {}, set()
    for line in output.splitlines():
        d, kind, steps, x, y, z = map(int, line.split())
        if steps == 2:
            q = tuple((y >> i) & 1 for i in range(4+d))
            assert z == direct(rows, tables, d, kind, x, q, steps)
            audit.add((d, kind, x, y))
        else:
            assert steps == 500 and (d, kind) not in found
            found[d, kind] = x, y, z
    assert len(audit) == 36
    assert found == {
        (0, 0): (1761943, 3376758, 3376758),
        (0, 1): (0, 561220, 561220),
        (0, 2): (0, 1668927, 1668927),
        (1, 0): (324014, 361540, 361540),
        (2, 0): (157044, 157044, 157045),
        (3, 0): (27693, 27693, 27693),
    }
    assert min(found[d, 0][0] for d in range(4))*1100 > 30_000_000
    print('Delay, target (0 any, 1 tap, 2 parity), min, min from first bit, same from zero queue')
    for (d, kind), triple in sorted(found.items()):
        print(d, kind, *triple)


def verify():
    physical_checks()
    rows = catalogue()
    tables = scores(rows)
    exits(rows, tables)
    with TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/'delay')
        run(['c++', '-std=c++17', '-O3', str(Path(__file__).with_suffix('.cpp')),
             '-o', exe], check=True)
        out = run([exe], check=True, text=True, input=encode(rows, tables), capture_output=True)
        check_entries(rows, tables, out.stdout)


if __name__ == '__main__':
    verify()
