"""Compare signed affine interpolation against inverse steps, in thirds of turns."""
for K in range(16):
    speed = (-2)**K
    for k in range(K+1):
        inv = pow(2**k, -1, 3)
        for n in range(2**k+1):
            actual = (speed*n // (2**k)) % 3
            assert actual == n*inv % 3
    # Minimum sampled displacement among all possible integer windings.
    marks = [(n*pow(2**K, -1, 3)) % 3 for n in range(2**K+1)]
    diffs = (abs(a-b) for a, b in zip(marks, marks[1:]))
    assert sum(min(d, 3-d) for d in diffs) == 2**K
print("All nested levels through depth 15 matched")
