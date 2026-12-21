"""Independent exhaustive checks of the promised regions and central probes."""
from collections import Counter
from itertools import combinations, product


def check(n, expected):
    cells = list(product(range(n), repeat=2))
    edges = [(i, j) for i, (a, b) in enumerate(cells)
             for j, (c, d) in enumerate(cells) if (a-c, b-d) in [(0, 1), (1, 0)]]
    lines = [{i for i, p in enumerate(cells) if p[k] == r}
             for r in range(n) for k in range(2)]
    centre = {i for i, p in enumerate(cells) if max(abs(2*v-n+1) for v in p) <= 1}
    counts = Counter()
    for x in product([0, 1], repeat=n*n):
        if sum(x[i] != x[j] for i, j in edges) > n:
            continue
        marked = {i for i, bit in enumerate(x) if bit}
        if any(line < marked for line in lines):
            continue
        counts[len(marked & centre)] += 1
        for bit in (0, 1):
            y = [v ^ bit for v in x]
            d = [y[i*(n+1)] for i in range(n)]
            if 2*sum(d) == n:
                assert all(y[j*n+i] == bit for j, i in product(range(n), repeat=2)
                           if d[j] == 0 and d[i] == 1)
            else:
                assert (2*sum(d) > n) == bit
            for sample in combinations(centre, 1 if n == 3 else 3):
                assert (2*sum(y[i] for i in sample) > len(sample)) == bit
    assert counts == expected
    print(n, "zero-region states by central errors", dict(counts))


if __name__ == "__main__":
    check(3, {0: 21})
    check(4, {0: 47, 1: 8})
