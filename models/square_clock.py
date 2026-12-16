"""Reversible four-card clocks and records of the classical magic square."""
from collections import Counter
from itertools import product


def tick(state, delta=0, coupled=True, *, symmetric=False):
    if not state:
        raise ValueError("the state must contain at least one card")
    seam = sum(state[1:]) if coupled else 0
    total = state[0]+seam
    return state[1:]+((delta-total if symmetric else total+delta) % 4,)


def undo(state, delta=0, coupled=True, *, symmetric=False):
    if not state:
        raise ValueError("the state must contain at least one card")
    seam = sum(state[:-1]) if coupled else 0
    first = delta-state[-1]-seam if symmetric else state[-1]-seam-delta
    return (first % 4,)+state[:-1]


def sequence(state, n, delta=0, coupled=True, *, symmetric=False):
    for _ in range(n):
        yield state[0]
        state = tick(state, delta, coupled, symmetric=symmetric)


def answers(i, j, a, b):
    def mask(key, u, v):
        x, y = divmod(key, 2)
        return (x, y, x ^ y)[(u+v) % 3]
    return (tuple(int(i == 0 and q != 2) ^ mask(a, i, q) for q in range(3)),
            tuple(int(q == 0) ^ mask(b, q, j) for q in range(3)))


def recover(question, triple, side):
    if side not in (0, 1) or question not in range(3):
        raise ValueError("invalid question or side")
    for key in range(4):
        if answers(question, question, key, key)[side] == tuple(triple):
            return key
    raise ValueError("illegal triple")


def residual(cards):
    if len(cards) < 2:
        raise ValueError("need at least two cards")
    return (cards[-1]-sum(cards[:-1])) % 4


def law(k, delta, coupled=True, *, symmetric=False):
    if k < 1:
        raise ValueError("k must be positive")
    return Counter(tuple(sequence(w, k+1, delta, coupled, symmetric=symmetric))
                   for w in product(range(4), repeat=k))


def omit(hist, j):
    out = Counter()
    for w, count in hist.items():
        out[w[:j]+w[j+1:]] += count
    return out


if __name__ == "__main__":
    for k in range(1, 6):
        a, b = law(k, 0), law(k, 1)
        print(f"k={k} states={len(a)} common complete records={len(a & b)} "
              f"equal deletion laws={sum(omit(a,j)==omit(b,j) for j in range(k+1))}/{k+1}")
