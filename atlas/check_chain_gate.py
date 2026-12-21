"""Independent finite periodic check by counting all Boolean tables on quotient sets."""
def counts(mask, kernel):
    # Attainable differences on this support form a subgroup. A recoverable
    # question is constant on cosets. Each quotient bit has two linear weights.
    classes = (1 << mask.bit_count()) // len({z & mask for z in kernel})
    return (1 << classes) - 2*classes


def kernels(n):
    rows = list(range(1 << n))
    result = []
    for _ in range(9):
        result.append([x for x, y in enumerate(rows) if not y])
        rows = [y ^ ((y >> 1) | ((y & 1) << (n-1))) for y in rows]
    return result


def loses(mask, kernel, m):
    return counts(mask, kernel[m]) > counts(mask, kernel[m+1])


small = kernels(8)
large = kernels(16)
for m, expected in enumerate([2, 3, 3, 5, 4, 6, 8, None]):
    minimum = min((s.bit_count() for s in range(256) if loses(s, small, m)), default=None)
    assert minimum == expected
    limit = (1 << m.bit_count())+1
    assert not any(loses(s, large, m) for s in range(1 << 16) if s.bit_count() < limit)
    p = 1 << m.bit_length()
    witness = (1 << p) | sum(1 << i for i in range(m+1) if i & m == i)
    assert loses(witness, large, m) and witness.bit_count() == limit
    print(m+1, minimum, limit)
