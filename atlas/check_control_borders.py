"""Compare border forecasts with direct periodic extension."""
from itertools import product


def cover(u, k, l):
    # Take every genuine border inside the relevant interval.
    borders = [d for d in range((len(u)+1)//2) if u.startswith(u[len(u)-d:])]
    assert (len(u)+1)//2 <= (2*k << l)
    def reduce(ds, depth):
        if not ds:
            return set()
        if not depth:
            return set(ds)
        b = ds[-1]
        if any(b-d < k for d in ds[:-1]):
            return set(range(k)) | set(range(max(0, b-k+1), b+1))
        half = 2*k << (depth-1)
        high = [d for d in ds[:-1] if d >= half]
        return {b, *high[:1]} | reduce([d for d in ds[:-1] if d < half], depth-1)
    reps = reduce(borders, l)
    assert len(reps) <= 2*k+2*l
    candidates = {u[d:d+k] for d in reps}
    actual = {u[d:d+k] for d in borders}
    assert actual <= candidates
    return actual


def direct(u, k):
    P = len(u)
    histories = {(u[:p] * ((P+k)//p + 1))[:P+k] for p in range(1, P+1)}
    return {s[P:] for s in histories if s.startswith(u)}


if __name__ == "__main__":
    checks = 0
    for P in range(2, 14):
        for bits in product("01", repeat=P):
            u = "".join(bits)
            for k in range(1, P//2+1):
                assert cover(u, k, 3) == direct(u, k)
                checks += 1
    # Long runs have multiple distinct forecasts close to the longest border.
    u = "0"*8+"1"+"0"*8
    assert len({u[d:d+3] for d in range(5, 9)}) == 4
    for P, k, l in [(1000, 9, 5), (1000000, 11, 15)]:
        R = 2*k+2*l
        assert 2*k <= P and (P+1)//2 <= (2*k << l) and 1+R*(R-1)//2 < 2**k
        for n in [1, 2, 3, 31, 101]:
            u = (("0"*(n-1)+"1")*(P//n+1))[:P]
            if P == 1000:
                assert cover(u, k, l) == direct(u, k)
        print(P, "period ceiling, sufficient readings", P+k)
    print(checks, "exhaustive prefix and horizon comparisons passed")
