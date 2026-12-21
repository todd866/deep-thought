"""Compute all insufficient schedules from odd initial rows, without the recurrence."""
def budget(n, d):
    p = 1 << (d.bit_length()-1)
    return 1 if n <= p else 1 + 2*budget(n-p, d-p)


def check(n, d):
    # An odd row invisible at the queried ticks is indistinguishable from zero.
    # Conversely any two conflicting rows give such a row by XOR.
    bad = bytearray(1 << d)
    for x in range(1, 1 << n, 2):
        # Use all odd-parity states by choosing bit 0 after enumerating the rest.
        x ^= 1 ^ (x.bit_count() & 1)
        mask = 0
        for t in range(d):
            mask |= (1-(x & 1)) << t
            x ^= x >> 1
        bad[mask] = 1
    for i in range(d):
        b = 1 << i
        for m in range(1 << d):
            if m & b and bad[m]:
                bad[m ^ b] = 1
    best = min(m.bit_count() for m, flag in enumerate(bad) if not flag)
    expected = min((1 << j.bit_count())-1 for j in range(n, d+1))
    assert best == budget(n, d) == expected
    return len(bad)


if __name__ == '__main__':
    print(sum(check(n, d) for d in range(1, 16) for n in range(1, d+1)), 'schedules')
    for n in (11, 23, 1023):
        print(n, [(d, budget(n,d)) for d in range(n, (1 << n.bit_length())+1)
                  if d == n or budget(n,d) != budget(n,d-1)])
