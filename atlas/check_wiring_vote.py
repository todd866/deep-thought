"""Independent finite checks for a thermal clock driven by its last swaps."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations, product
from math import comb

SIGNS = (-1, 1)
P = F(3, 4)


def vote(seq):
    return 1 if sum(seq) > 0 else -1


def sign(w):
    return (-1)**sum(a > b for j, b in enumerate(w) for a in w[:j])


def memory(tape, w):
    return tuple(sign(w)*(-1)**(len(tape)-i)*c for i, c in enumerate(tape))


def colour(tape, q):
    return q*vote(tuple((-1)**(len(tape)-i)*c for i, c in enumerate(tape)))


def switch(w, b, c):
    i = 2*b + (c < 0)
    return w[:i]+(w[i+1], w[i])+w[i+2:]


def rails(x):
    return int(x > 0), int(x < 0)


def forward(state, b):
    w, tape, h, cold = state
    if h == cold:
        return state
    c = colour(tape, h-cold)
    return (switch(w, b, c), tape[1:]+(c,), *rails(tape[0]))


def undo(out, b):
    w, tape, h, cold = out
    if h == cold:
        return out
    c = tape[-1]
    old = (h-cold,)+tape[:-1]
    return (switch(w, b, c), old, *rails(colour(old, c)))


def test_gates(n, m):
    count = 0
    for w, tape, h, cold, b in product(permutations(range(n)),
                                       product(SIGNS, repeat=m),
                                       range(2), range(2), range(n//2)):
        state = (w, tape, h, cold)
        out = forward(state, b)
        assert undo(out, b) == state and forward(undo(state, b), b) == state
        v, after, a, d = out
        assert h+cold == a+d
        if h != cold:
            y = memory(tape, w)
            assert memory(after, v) == y[1:]+(vote(y)*(h-cold),)
        count += 1
    return count


def word_mass(word):
    return 3**max(word.count(1), word.count(-1))


def stationary(m):
    """Stationary balance, outgoing heat and actual path reversal, n=3."""
    pi = {}
    for w, tape in product(permutations(range(3)), product(SIGNS, repeat=m)):
        pi[w, tape] = word_mass(memory(tape, w))
    nxt = Counter()
    heat = 0
    flips = 0
    for (w, tape), mass in pi.items():
        for h, c in product(range(2), repeat=2):
            v, u, _, out = forward((w, tape, h, c), 0)
            wt = mass*(1 if c else 3)
            nxt[v, u] += wt
            heat += wt*(out-c)
            flips += wt*(vote(memory(tape, w)) != vote(memory(u, v)))
    assert nxt == Counter({key: 8*x for key, x in pi.items()})
    assert heat == sum(pi.values())
    assert F(flips, 4*sum(pi.values())) == switch_rate(m)
    return pi


def movie(m, depth):
    """Aggregate all wire movies, including holds. Sum over hidden tapes."""
    dist = {((w,), tape): v for (w, tape), v in stationary(m).items()}
    for _ in range(depth):
        nxt = defaultdict(int)
        for (path, tape), v in dist.items():
            for q, mass in ((-1, 1), (0, 4), (1, 3)):
                w, u, _, _ = forward((path[-1], tape, *rails(q)), 0)
                nxt[path+(w,), u] += v*mass
        dist = nxt
    paths = Counter()
    for (path, _), v in dist.items():
        paths[path] += v
    assert all(v == paths[path[::-1]] for path, v in paths.items())
    return len(paths)


def binom(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def majority_mass(m, p=P):
    return sum(comb(m, k)*p**k*(1-p)**(m-k) for k in range(m//2+1, m+1))


def switch_rate(m, p=P):
    r = m//2
    return comb(2*r, r)*(p*(1-p))**(r+1)/majority_mass(m, p)


def direct(m, T, minimum, warm=False):
    """Exact distribution on the surviving signed windows and net steps."""
    dist = {(y, 0): (word_mass(y) if warm else 1) for y in product(SIGNS, repeat=m)
            if vote(y) > 0}
    den = sum(dist.values())*4**T
    for _ in range(T):
        nxt = defaultdict(int)
        for (y, net), v in dist.items():
            for q in SIGNS:
                u = y[1:]+(q,)
                if vote(u) > 0:
                    nxt[u, net+q] += v*(3 if q == 1 else 1)
        dist = nxt
    return F(sum(v for (_, net), v in dist.items() if net >= minimum), den)


def det(a):
    """Fraction-free elimination on small path matrices."""
    a = [row.copy() for row in a]
    s, prev = 1, 1
    for j in range(len(a)-1):
        if a[j][j] == 0:
            pivot = next((i for i in range(j+1, len(a)) if a[i][j]), None)
            if pivot is None:
                return 0
            a[pivot], a[j] = a[j], a[pivot]
            s *= -1
        for i in range(j+1, len(a)):
            for k in range(j+1, len(a)):
                v = a[i][k]*a[j][j]-a[i][j]*a[j][k]
                assert v % prev == 0
                a[i][k] = v//prev
        prev = a[j][j]
    return s*a[-1][-1]


def blocks(m, count, minimum, warm=False):
    """Nonintersecting path sum for a fair or stationary starting tape."""
    r = m//2
    values = range(r+1, m+1)
    top = 0
    for ks in product(values, repeat=count+1):
        net = 2*sum(ks[1:])-count*m
        if net < minimum:
            continue
        starts = [0]
        for k in ks[:-1]:
            starts.append(starts[-1]+k-r)
        ends = [x+k for x, k in zip(starts, ks)]
        ways = det([[binom(m, y-x) for y in ends] for x in starts])
        assert ways >= 0
        top += ways*3**sum(ks[1:])*(3**ks[0] if warm else 1)
    den = sum(comb(m, k)*(3**k if warm else 1) for k in values)
    return F(top, den*4**(count*m))


def retain(m):
    r = m//2
    c = majority_mass(m)
    return c-F(comb(m, r), 2**m)*(c-F(3**(r+1), 2**(m+1)))


def contest():
    for m in (1, 3, 5, 7, 9):
        assert retain(m) == blocks(m, 1, -m)
        for count, warm in product(range(1, 4), (False, True)):
            for goal in (-m*count, m*count//3):
                assert blocks(m, count, goal, warm) == direct(m, count*m, goal, warm)
    for warm in (False, True):
        scores = {}
        for m in (1, 3, 25):
            a = direct(m, 75, 25, warm) if m < 25 else blocks(m, 3, 25, warm)
            scores[m] = (100-m)*(1+a)
            print('stationary' if warm else 'fair', m, 'chance', f'{float(a):.10g}',
                  'score', f'{float(scores[m]):.10f}')
            if not warm and m == 25:
                print('exact success fraction', a)
        assert scores[3] < 99 < scores[1] < 100 < 131 < scores[25]
    progress_fail = sum(F(comb(75, k)*3**k, 4**75) for k in range(50))
    bound = retain(25)-50*switch_rate(25)*majority_mass(25)-progress_fail
    assert bound > F(3, 4) and 97*(1+F(27, 32)**25) < 99
    assert bound <= blocks(25, 3, 25)
    print('fair lower bound', float(bound))
    for m in (1, 3, 25, 101):
        print('m', m, 'mean gap between switches', float(1/switch_rate(m)))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to enable the audit')
    print('gate cases', sum(test_gates(n, m) for n, m in ((3, 1), (3, 3), (3, 5), (5, 3))))
    print('movies', movie(3, 6))
    for size in (1, 5, 7):
        stationary(size)
    contest()
