"""Check the witness by direct truth tables and the Boolean Möbius transform."""
def check(m, d):
    p = 1 << m.bit_length()
    sites = [i for i in range(m+1) if i & m == i]
    controls = [p << r for r in range(d-1)]
    n = len(sites) + len(controls)
    assert n == (1 << m.bit_count()) + d-1
    table = []
    for word in range(1 << n):
        x = sum(((word >> i) & 1) << j for i,j in enumerate(sites))
        enabled = all(((word >> (len(sites)+r)) ^ x) & 1 for r in range(len(controls)))
        for _ in range(m):
            x ^= x >> 1
        table.append((x & 1) * enabled)
    for i in range(n):
        for mask in range(1 << n):
            if mask & (1 << i):
                table[mask] ^= table[mask ^ (1 << i)]
    terms = [i for i, a in enumerate(table) if a]
    assert max(i.bit_count() for i in terms) == d
    assert all(any(i & (1 << j) for i in terms) for j in range(n))
    return len(table)


print(sum(check(m,d) for m in range(15) for d in range(1,8)),
      "assignments across 105 degree witnesses")
