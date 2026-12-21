"""Exact sector-readout tests for every hidden slot in a known-history class."""
from math import prod


def check(known, hidden, k):
    q, r = prod(known), prod(hidden)
    signatures = {}
    for slot in range(k % q, q*r, q):
        labels = {p: p - slot % p for p in known + hidden}
        assert all(labels[p] == p - k % p for p in known)
        trace = []
        for n in range(r-1):
            # The mask uses only the known class k and the current crossing.
            shift = {p: k % p - n % p for p in known}
            trace.append(all((n + b + shift.get(p, 0)) % p == 0
                             for p, b in labels.items()))
        assert tuple(trace) not in signatures
        signatures[tuple(trace)] = slot
    assert len(signatures) == r
    if r > 1:
        assert len({trace[:-1] for trace in signatures}) == r-1
    print(f"{r} schedules, {r-1} masked crossings, {q*r-q} passive worst case")


if __name__ == "__main__":
    check([11, 13], [17], 42)
    check([11], [13, 17], 42)
    check([11, 13, 17, 19, 23, 29, 31, 37, 41, 43], [47], 42)
