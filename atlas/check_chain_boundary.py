"""Check the finite boundary permutation by direct evolution."""
def trace(x, n):
    out = 0
    for t in range(n):
        out |= (x & 1) << t
        x ^= x >> 1
    return out


cases = 0
for n in range(11):
    for m in range(n+1):
        width = n-m
        mask = (1 << width)-1
        for y in range(1 << width):
            edges = set()
            suffix = trace(y, width) << m
            for b in range(1 << m):
                x = trace(suffix | b, n)
                assert trace(x, m) == b
                for _ in range(m):
                    x ^= x >> 1
                assert x & mask == y
                edges.add(x >> width)
                cases += 1
            assert edges == set(range(1 << m))
print(cases, "boundary encodings checked")
