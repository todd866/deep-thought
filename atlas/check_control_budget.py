"""Independent exhaustive binary experiments with periodic backgrounds."""
from functools import cache


def histories(P, N):
    return frozenset(sum(((word >> (i % p)) & 1) << i for i in range(N))
                     for p in range(1, P+1) for word in range(1 << p))


def adaptive(P, N):
    """Exact minimax on sets of remaining tapes under the two hypotheses."""
    @cache
    def branch(xs, bit):
        return frozenset(x >> 1 for x in xs if x % 2 == bit)

    @cache
    def win(xs, ys, left):
        if not xs or not ys:
            return True
        if left == 0:
            return False
        return any(all(win(branch(xs, b), branch(ys, b ^ a), left-1)
                       for b in (0, 1)) for a in (0, 1))

    worlds = histories(P, N)
    return win(worlds, worlds, N)


def block_test(P):
    R = P-P//2
    k = (R*(R-1)//2 + 1).bit_length()
    groups = {}
    for tape in histories(P, P+k):
        groups.setdefault(tape % (1 << P), set()).add(tape >> P)
    for xs in groups.values():
        assert len(xs) <= R
        forbidden = {x ^ y for x in xs for y in xs}
        a = next(j for j in range(1 << k) if j not in forbidden)
        assert xs.isdisjoint(y ^ a for y in xs)
    return P+k


if __name__ == "__main__":
    for P in range(2, 11):
        short = histories(P, 2*P-2)
        assert len({x ^ y for x in short for y in short}) == 1 << (2*P-2)
        long = histories(P, 2*P-1)
        assert all(x ^ 1 not in long for x in long)
        limit = block_test(P)
        optimum = next(n for n in range(P+1, limit+1) if adaptive(P, n))
        print(P, "fixed", 2*P-1, "adaptive", optimum, "block bound", limit)
