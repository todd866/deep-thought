"""Enumerate every initial configuration and two cycles of each small chain."""
from collections import Counter

cases = 0
for n in range(1, 14):
    size = 1 << n
    period = 1 << (n-1).bit_length()
    by_parity = [Counter(), Counter()]
    history = set()
    mask = sum(1 << (j-1) for j in range(1, n+1) if (j & n) == j)
    assert mask.bit_count() == (1 << n.bit_count()) - 1
    for start in range(size):
        x, word = start, 0
        label = x.bit_count() % 2
        for t in range(2*period):
            y = x & 1
            by_parity[label][t, y] += 1
            if t < n:
                word |= y << t
            x ^= x >> 1
            if (t+1) % period == 0:
                assert x == start
            cases += 1
        assert (word & mask).bit_count() % 2 == label
        history.add(word)
    assert len(history) == size
    for t in range(2*period):
        if (t+1) % period == 0:
            assert all(by_parity[b][t, b] == size//2 for b in range(2))
        else:
            assert all(c[t, b] == size//4 for c in by_parity for b in range(2))
    print(n, n-1, period-1)
print(cases, "state/tick pairs")
