"""Finite independent checks for a clock built out of attached cells."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import sqrt
from random import Random

# A slot holds (orientation, two-bit event, masked digit, six-state wheel).
def lane(word, a):
    return (word >> a) & 1


def radix(bank, j):
    return 2 + (bank[j][0] == (bank[j-1][0] if j else 0))


def turn(bank, count, step):
    for i in range(count):
        if not step:
            break
        a, w, p, y = bank[i]
        r = radix(bank, i)
        step, new = divmod(y % r + step, r)
        bank[i] = a, w, p, y-y % r+new


def phase(bank, n):
    return bank[0][3] % radix(bank, 0) % 2 if n else 0


def gate(C, n, h, x, threshold, cost):
    edge = n+h
    if not 1 <= edge <= C:
        return n, h, x, 0
    leak = threshold < Q(edge, cost+edge)
    if not leak and x == h:
        return n, h, x, 0
    step = 2*h-1
    return n+step, 1-h, x if leak else 1-x, 0 if leak else step


def read(bank, n):
    mask = 0
    for i in range(n):
        j = i if i < n-1 else i-1
        a = bank[j][0] if j >= 0 else 0
        mask ^= lane(bank[n-1-i][1], a)
    return mask


def forward(state, U, replay, cost):
    n, bank, spare, h, d, b, other = state
    bank = list(bank)
    C = len(bank)
    b ^= 2*phase(bank, n)
    r, idle = (other, b) if replay else (b, other)
    x = bank[n-1][2] ^ read(bank, n) if n else d ^ lane(b, 0)
    w, p = r, d
    for i in range(n):
        a, old, delay, y = bank[i]
        bank[i] = a, w, p ^ lane(b, a), y
        w, p = old, delay
    if n < C:
        spare, bank[n] = bank[n], spare
    m, h1, x1, step = gate(C, n, h, x, U, cost)
    turn(bank, min(n, m), step)
    assert n+h == m+h1
    return m, tuple(bank), spare, h1, x1, w, idle


def backward(out, U, replay, cost):
    m, bank, spare, h1, x1, out_w, idle = out
    bank = list(bank)
    C = len(bank)
    n, h, x, step = gate(C, m, h1, x1, U, cost)
    turn(bank, min(n, m), step)
    if n < C:
        spare, bank[n] = bank[n], spare
    r = bank[0][1] if n else out_w
    b, other = (idle, r) if replay else (r, idle)
    W = [v[1] for v in bank[1:n]] + [out_w]
    data = [bank[i][2] ^ lane(b, bank[i][0]) for i in range(n)]
    for i in range(n):
        a, _, _, y = bank[i]
        bank[i] = a, W[i], data[i+1] if i < n-1 else 0, y
    if n:
        a, w, _, y = bank[n-1]
        bank[n-1] = a, w, x ^ read(bank, n), y
    d = data[0] if n else x ^ lane(b, 0)
    b ^= 2*phase(bank, n)
    return n, tuple(bank), spare, h, d, b, other


def check_permutations():
    rng = Random(7113)
    def slot():
        return rng.randrange(2), rng.randrange(4), rng.randrange(2), rng.randrange(6)
    signs = set()
    for _ in range(20000):
        C = rng.randrange(1, 10)
        n = rng.randrange(C+1)
        replay, U = rng.randrange(2), Q(rng.randrange(31), 31)
        state = (n, tuple(slot() for _ in range(C)), slot(), rng.randrange(2),
                 rng.randrange(2), rng.randrange(4), rng.randrange(4))
        out = forward(state, U, replay, 5)
        assert backward(out, U, replay, 5) == state
        assert forward(backward(state, U, replay, 5), U, replay, 5) == state
        signs.add((replay, out[0]-n))
    assert len(signs) == 6
    # A single disagreement and the same two external packets. The
    # first step holds, then the control phase decides whether to attach.
    for y in range(2):
        blank = (0, 0, 0, 0)
        state = (1, ((1, 0, 0, y), blank), blank, 0, 0, 0, 0)
        out = forward(state, Q(9, 10), False, 5)
        assert out[0] == 1
        again = (1, out[1], blank, 1, 0, 0, 0)
        assert forward(again, Q(9, 10), False, 5)[0] == 2-y
    for n in range(1, 7):
        for orient in product(range(2), repeat=n):
            bank = [(a, 0, 0, 0) for a in orient]
            period = 1
            for j in range(n):
                period *= radix(bank, j)
            original = bank.copy()
            for t in range(1, period+1):
                turn(bank, n, 1)
                assert (bank == original) == (t == period)


def rates(e, cost, good):
    r = Q(e, cost+e)
    if good:
        return (3+r)/10, (3+9*r)/20
    return (1+r)/5, 3*(1+r)/10


def probabilities(w, fresh, C, cost, replay):
    n = len(w)
    good = (n > 0 and not replay and not fresh and
            w[-1] == (w[-2] if n > 1 else 0))
    return (rates(n+1, cost, good)[0] if n < C else 0,
            rates(n, cost, good)[1] if n else 0)


def stationary(C, cost, replay):
    """Balance every oriented word and age, including both end walls."""
    pi = {((), False): 1/rates(1, cost, False)[0]}
    for n in range(1, C+1):
        for w in product(range(2), repeat=n):
            visit = sum(pi.get((w[:-1], f), 0)
                        * probabilities(w[:-1], f, C, cost, replay)[0]
                        for f in (False, True))/2
            pi[w, True] = visit
            pi[w, False] = visit*(1-rates(n, cost, False)[1])/probabilities(
                w, False, C, cost, replay)[1]
    incoming, levels = defaultdict(Q), defaultdict(Q)
    for (w, f), mass in pi.items():
        levels[len(w)] += mass
        u, d = probabilities(w, f, C, cost, replay)
        incoming[w, False] += mass*(1-u-d)
        if d:
            incoming[w[:-1], False] += mass*d
        if u:
            for a in range(2):
                incoming[w+(a,), True] += mass*u/2
    assert dict(incoming) == pi
    v = Q(0)
    for n, q in levels.items():
        if replay:
            assert q == levels[0]*Q(2, 3)**n
        v += q*(Q(3*n, 5*(cost+n))-(Q(2*(n+1), 5*(cost+n+1)) if n<C else 0))
    assert (v == 0) if replay else (v > 0)
    return len(pi)


def driver_test(replay):
    """Propagate all occupied tapes for C=2. Colours are post-phase.
    Integrate unused parts, wheel positions and dormant slots out exactly.
    """
    C, cost = 2, 4
    spawn = list(product(range(2), range(4), range(2), (0,)))
    # U on 15 atoms resolves both thresholds at cost 4.
    transition = {}
    for n, x in product(range(C+1), range(2)):
        count = defaultdict(int)
        for h, j in product(range(2), range(15)):
            m = gate(C, n, h, x, Q(j, 15), cost)[0]
            count[m] += 2 if h else 3
        transition[n, x] = count
    dist = {((), False): 1}
    total = 1
    for _ in range(8):
        out, check, parity = defaultdict(int), defaultdict(int), defaultdict(int)
        for (bank, fresh), weight in dist.items():
            n = len(bank)
            word = tuple(s[0] for s in bank)
            fair = not n or replay or fresh or radix(bank, n-1) == 2
            if n:
                signal = bank[-1][2] ^ read(bank, n)
                check[word, fresh] += weight*((2 if fair else 4)*signal-1)
                if not fair:
                    bits = tuple(lane(bank[n-i-1][1], word[i]) for i in range(n))
                    parity[word, bits, signal] += weight
            for d, b in product(range(2), range(4)):
                x = signal if n else d ^ lane(b, 0)
                for r in (range(4) if replay else (b,)):
                    ways = weight*(1 if d else 3)*(1 if replay else 4)
                    shifted = tuple((a, r if i == 0 else bank[i-1][1],
                                     (d if i == 0 else bank[i-1][2]) ^ lane(b, a), 0)
                                    for i, (a, _, _, _) in enumerate(bank))
                    for m, mult in transition[n, x].items():
                        if m > n:
                            for tail in spawn:
                                out[shifted+(tail,), True] += ways*mult
                        else:
                            out[shifted[:m], False] += ways*mult*16
        assert not any(check.values())
        for word in {key[0] for key in parity}:
            base = parity[word, (0,)*len(word), 1]
            for bits in product(range(2), repeat=len(word)):
                assert parity[word, bits, 1] == base > 0
                assert parity[word, bits, 0] == 3*base
        total *= 4*4*4*5*15*16
        assert sum(out.values()) == total
        dist = out
    return len(dist)


def internal_route():
    def a(v):
        x, y, z = v
        return -y, x, z

    def b(v):
        x, y, z = v
        return x, -z, y

    blank = (0, 0, 0, 0)
    outcomes = []
    for first, second in ((a, b), (b, a)):
        v = (1, 1, 1)
        mid = first(v)
        end = second(mid)
        assert all(tuple(t*t for t in state) == v for state in (mid, end))
        flip = int(end[0]*end[2] < 0)
        assert {p ^ (2*flip) for p in range(4)} == set(range(4))
        packet = (1, ((1, 0, 0, 0), blank), blank, 0, 0, 2*flip, 0)
        u = Q(9, 10)
        out = forward(packet, u, False, 5)
        assert backward(out, u, False, 5) == packet
        assert out[0] == 1
        outcomes.append(forward((1, out[1], blank, 1, 0, 0, 0), u, False, 5)[0])
    assert outcomes == [1, 2]


def refinement():
    # Repeated clock readings, different visible states. Count marked
    # observations separately from uniform sampling of all hidden positions.
    for waits in product(range(5), repeat=4):
        nodes = [(x, i) for x, w in enumerate(waits) for i in range(w+1)]
        succ = {(x, i): ((x+1) % 4, 0) if i == waits[x] else (x, i+1)
                for x, i in nodes}
        assert set(succ.values()) == set(nodes)
        cursor = (0, 0)
        marks, seen = [], []
        for _ in nodes:
            x, i = cursor
            if i == 0:
                marks.append(x)
            if x % 2 == 0:
                seen.append(x)
            cursor = succ[cursor]
        assert cursor == (0, 0) and marks == list(range(4))
        assert Q(seen.count(0), len(seen)) == Q(1+waits[0], 2+waits[0]+waits[2])


def bounds():
    k = 32
    M, B, H = 200*k, 50*k, 4**k
    failure = H*Q(60, 61)**(M-B)+Q(4000000, H)
    assert failure < Q(22, 10**14)
    assert H >= 2000*(3**k+M)
    replay = (200*M+1)*Q(2, 3)**M
    assert replay < Q(1, 10**1100)
    root = (sqrt(601)-21)/40
    print(f'k={k}, mean assembly <= {200*M}, failure <= {float(failure):.7g}')
    print(f'limiting scaled length = {root:.8f}, signed steps/event = {root/(5*(1+root)):.8f}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to enable the audit')
    check_permutations()
    internal_route()
    refinement()
    print('20,000 round trips, phase feedback, 126 wheel words, 625 refinements')
    print('tape states at step eight:', [driver_test(replay) for replay in (False, True)])
    print('stationary balances:', sum(stationary(C, cost, replay)
          for C, cost, replay in product(range(1, 8), (1, 4, 8000), (False, True))))
    bounds()
