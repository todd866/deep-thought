"""Exact enumerations using unnormalised equal-mass count tables."""
from itertools import product


def check(d, n):
    size = 1 << n
    signs = [(-1)**x.bit_count() for x in range(size)]
    contrast = sum(a*b for a, b in zip(signs, d))
    full = sum(map(abs, d))
    erased = [sum(abs(d[x]+d[x | bit]) for x in range(size) if not x & bit)
              for bit in (1 << i for i in range(n))]
    residual = sum(abs(size*v-contrast*s) for v, s in zip(d, signs))
    assert abs(contrast) <= full <= abs(contrast)+sum(erased)
    assert residual <= size*sum(erased)
    return full, abs(contrast), erased


count = 0
for n in range(1, 4):
    for d in product(range(-2, 3), repeat=2**n):
        if sum(d) == 0:
            check(d, n)
            count += 1
for n in range(2, 9):
    size = 1 << n
    assert check([(-1)**x.bit_count() for x in range(size)], n) == (size, size, [0]*n)
    for i in range(n):
        d = [(-1)**(x & ~(1 << i)).bit_count() for x in range(size)]
        assert check(d, n) == (size, 0, [size*int(j == i) for j in range(n)])
print(count, "balanced signed tables checked plus sharpness examples through eight bits")
