"""Exact small checks for EVENT_ARCHIVE.md. Run python3 -B atlas/check_event_archive.py."""
from fractions import Fraction as Q
from itertools import product
from math import lcm

from check_five_wire_relay import A, BATCH, PROPOSE, law


def capacity(k, r, n):
    ans = k
    for j in range(1, n + 1):
        k = (k + r - 1) // r
        ans += k << j
    return ans


def peak(n, r, m):
    if m < n + r + 1:
        return None
    if m == n + r + 1:
        return m - 1
    return r + 2 if m < (r + 1)*n else r + 1


def grid():
    count = 0
    for n, r in product(range(2, 13), range(2, 9)):
        for m in range((r+1)*n + 3):
            size = 1 << m
            k = size - (size >> r)
            # Independent expression using a single ceiling at each depth.
            def fits(w):
                terms = [((1 + ((k-1) >> (j*w))) << j) for j in range(n+1)]
                assert sum(terms) == capacity(k, 1 << w, n)
                return sum(terms) <= size

            # At w=m all nonempty widths are one, even if more bits are allowed.
            lo, hi = -1, m + 1
            while hi - lo > 1:
                mid = (lo + hi) // 2
                if fits(mid):
                    hi = mid
                else:
                    lo = mid
            assert peak(n, r, m) == (None if hi > m else hi)
            count += 1
    assert [peak(8, 3, m) for m in (12, 13, 32)] == [11, 5, 4]
    assert [peak(10**9, 48, m) for m in (10**9+49, 10**9+50, 49*10**9)] == [
        10**9+48, 50, 49]
    print(f"Minimum port agrees with the state sum on {count} binary budgets")


def writer(n, m, r, w):
    # Chronological tuples here. Lean stores the most recent symbol first.
    size, port = 1 << m, 1 << w
    k = size - (size >> r)
    labels = [(h, i) for j in range(n+1) for h in product((0, 1), repeat=j)
              for i in range(1 + ((k-1) >> (w*j)))]
    index = {label: x for x, label in enumerate(labels)}
    assert len(index) == len(labels) == capacity(k, port, n) <= size
    read = [h for h, _ in labels] + [()]*(size-len(labels))
    # Unused states can return any value. They carry no guarantee.
    moves, back = [], []
    domain = range(size * port)
    for b in (0, 1):
        table = {x*port: index[h+(b,), i//port]*port + i % port
                 for x, (h, i) in enumerate(labels) if len(h) < n}
        assert len(set(table.values())) == len(table)
        spare = iter(sorted(set(domain) - set(table.values())))
        move = [table[x] if x in table else next(spare) for x in domain]
        assert sorted(move) == list(domain)
        inv = [0] * len(move)
        for x, y in enumerate(move):
            inv[y] = x
        assert all(inv[move[x]] == x and move[inv[x]] == x for x in domain)
        moves.append(move)
        back.append(inv)
    for start in range(k):
        for j in range(n+1):
            for h in product((0, 1), repeat=j):
                x, spent = start, []
                for b in h:
                    x, out = divmod(moves[b][x*port], port)
                    spent.append(out)
                assert read[x] == h
                for b in reversed(h):
                    x, z = divmod(back[b][x*port + spent.pop()], port)
                    assert z == 0
                assert x == start
    print(f"{k} good starts x {2**(n+1)-1} histories, full {size*port}-state permutations")
    return port, read, moves, back


def parity(x):
    return x.bit_count() % 2


def swap(t, x):
    i, j = t
    return j if x == i else i if x == j else x


def correlations():
    for rate in (125, 2500):
        eig, prob = law(rate)
        den = lcm(*(p.denominator for p in prob))
        mass = [int(p*den) for p in prob]
        for t in PROPOSE:
            f = [(-1)**parity(swap(t, x)) for x in A]
            coeff = [Q(sum(f[x]*(-1)**parity(x & s) for x in A), 16) for s in A]
            assert coeff[15] in (1, Q(3, 4))
            direct = Q(sum(mass[d]*f[x]*f[x ^ d] for x in A for d in A), 16*den)
            assert direct == sum(eig[s.bit_count()]*coeff[s]**2 for s in A)
            assert direct >= Q(225, 6656) > Q(1, 30)
    print("All 240 swapped kernels agree with the spectral estimate")


def majority(bits):
    return int(2 * sum(bits) > len(bits))


def extract():
    for x in range(256):
        y = (x & 254) | parity(x)
        assert (y & 254) | parity(y) == x
    for g in range(1, 12, 2):
        for d in product((0, 1), repeat=g):
            rest = tuple(x ^ d[0] for x in d[1:])
            first = majority(d) ^ majority((0,)+rest)
            assert (first,) + tuple(x ^ first for x in rest) == d
    assert 50*180001 <= BATCH
    assert Q(180001, 1800) > 100 and Q(8, 3)**100 > 2**140
    assert Q(3, 10**13) + Q(1, 2**48) + Q(50*10**9+1, 2**140) < Q(31, 10**14)
    h = 10**9-256000
    assert h*(Q(7, 120) - Q(1, 1000)) > 50_000_000 and Q(2*h, 10**6) > 101
    print("Reversible majority through group size 11, finite resource and risk bounds")


def wiring(mask):
    # Assign addresses bijectively to the two halves of the output alphabet.
    halves = [iter(range(8)), iter(range(8, 16))]
    return tuple(next(halves[1 ^ parity(x & mask)]) for x in A)


def event(pi, u, t):
    i, j = t
    if pi[i] >> 3 != pi[j] >> 3 or u.bit_count() + (pi[u] >> 3) != 1:
        return None
    return pi[i] >> 3


def exchanged(pi, t):
    return tuple(pi[swap(t, x)] for x in A)


def cadence():
    for s in (15, 1, 2, 4, 8):
        pi, counts = wiring(s), [0, 0]
        for t in PROPOSE:
            new = exchanged(pi, t)
            for u in A:
                b = event(pi, u, t)
                assert event(new, u, t) == b
                if b is not None:
                    counts[b] += 1
        assert counts[0] == counts[1]
        assert Q(sum(counts), 16*len(PROPOSE)) == (Q(7, 48) if s == 15 else Q(7, 120))
    print("Five installed rules, both event rates and fair symbols")


def tick(pi, register, history):
    x, payload = register
    if history[-2:] == (0, 1):
        a = (x & 1) ^ (pi[x >> 1] >> 3)
        return (a << 4) | (x >> 1), payload ^ a
    a = x >> 4
    return ((x << 1) & 31) | (a ^ (pi[x & 15] >> 3)), payload ^ a


def feedback(port, read, moves, back):
    pi = wiring(15)
    swaps = [tuple(x for x in A if (pi[x] >> 3) == b)[:2] for b in (0, 1)]
    assert len(set(swaps[0]+swaps[1])) == 4
    outcomes = []
    for order in (swaps, swaps[::-1]):
        p, live, outputs = pi, 0, []
        for t in order:
            symbol = event(p, 0, t)
            p = exchanged(p, t)
            live, remainder = divmod(moves[symbol][live*port], port)
            outputs.append(remainder)
        history = read[live]
        # Both first encounters can have zero transfer. Next take one positive unit.
        out = tick(p, (1, 0), history)
        outcomes.append((p, history, out))
        for t in reversed(order):
            symbol = event(p, 0, t)
            live, z = divmod(back[symbol][live*port + outputs.pop()], port)
            assert not z
            p = exchanged(p, t)
        assert p == pi and live == 0
    left, right = outcomes
    assert left[0] == right[0] and left[1] == (0, 1) and right[1] == (1, 0)
    assert left[2] != right[2]
    for x in product(range(32), range(2)):
        assert tick(pi, tick(pi, x, (0, 1)), (1, 0)) == x
    print("Same wiring and transfers, next (register, payload) states", left[2], right[2])


if __name__ == "__main__":
    grid()
    correlations()
    extract()
    cadence()
    feedback(*writer(4, 8, 2, 4))
