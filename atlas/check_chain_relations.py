"""Enumerate periodic differences between two possible initial rows."""
cases = 0
for p in (1, 2, 4, 8, 16):
    full = (1 << p)-1
    kernels = [set() for _ in range(p+1)]
    for x in range(1 << p):
        z = x
        for m in range(p+1):
            if z == 0:
                kernels[m].add(x)
            if m == p-1:
                assert z == full*(x.bit_count() % 2)
            z ^= (z >> 1) | ((z & 1) << (p-1))
            cases += 1
    for m in range(1, p+1):
        q = 1 << (m-1).bit_length()
        assert len(kernels[m]) == 1 << m
        for d in range(1, p+1):
            visible = all((x & 1) == ((x >> (d % p)) & 1) for x in kernels[m])
            assert visible == (d % q == 0)
    for i in range(p):
        # The two possible ambiguity sets have identical projections after any deletion.
        mask = full ^ (1 << i)
        assert {x & mask for x in kernels[p-1]} == {x & mask for x in kernels[p]}
print(cases, "periodic row/tick pairs")
