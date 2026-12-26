"""A fixed-design state-count test for a binary record, with rational arithmetic."""
from fractions import Fraction as F
from random import Random


def margin(matrix):
    """Reciprocal entrywise absolute sum of the inverse, zero if singular."""
    n = len(matrix)
    rows = [[F(x) for x in row]+[F(i == j) for j in range(n)]
            for i, row in enumerate(matrix)]
    if not n or any(len(row) != 2*n for row in rows):
        raise ValueError("expected a nonempty square matrix")
    for j in range(n):
        pivot = next((i for i in range(j,n) if rows[i][j]), None)
        if pivot is None:
            return F(0)
        rows[j], rows[pivot] = rows[pivot], rows[j]
        rows[j] = [x/rows[j][j] for x in rows[j]]
        for i in range(n):
            if i != j:
                rows[i] = [x-rows[i][j]*y for x,y in zip(rows[i],rows[j])]
    return 1/sum(abs(x) for row in rows for x in row[n:])


def test_record(bits, m):
    """Preselect m and the length. Test the null of at most m-1 states."""
    if m < 2 or len(bits) < 2*m or any(x not in (0,1) for x in bits):
        raise ValueError("need complete binary blocks and m >= 2")
    n, k = len(bits)//(2*m), m-1
    left = [0]*k
    right = [0]*k
    pairs = [[0]*k for _ in range(k)]
    for b in range(n):
        end = (b+1)*2*m-1
        y = [bits[end-j] for j in range(k)]
        for i in range(k):
            right[i] += y[i]
            if bits[end-m-i]:
                left[i] += 1
                for j in range(k):
                    pairs[i][j] += y[j]
    cov = [[F(n*pairs[i][j]-left[i]*right[j], n*n) for j in range(k)] for i in range(k)]
    g = margin(cov)
    # exp(-x) <= (1+x/256)^(-256)
    return g, min(F(1), 4*k/(1+2*n*g*g/256)**256)


def sample(m, trials, seed, keep=.95, flip=.05):
    rng = Random(seed)
    state = rng.randrange(m)
    out = bytearray()
    for _ in range(2*m*trials):
        out.append((state == 0) != (rng.random() < flip))
        state = (state+1)%m if rng.random() < keep else rng.randrange(m)
    return out


if __name__ == "__main__":
    for m in (4,5):
        data = sample(m, 250000*5//m, 731)
        print(m, len(data), *map(float, test_record(data, 5)))
