"""Independent finite controls for the recurrence criterion."""
from itertools import product
from math import isqrt

cases = 0
for p in range(1, 5):
    words = range(1 << p)
    for schedule in range(1 << (2*p)):
        records = set()
        for m, h in product(words, repeat=2):
            records.add((h | (h << p)) ^ ((m | (m << p)) & schedule))
        covers = all(((schedule >> i) ^ (schedule >> (i+p))) & 1 for i in range(p))
        assert covers == (len(records) == 1 << (2*p))
        cases += 1
for p in range(1, 1001):
    for r in range(p):
        for b in (0, 1):
            n = r + p*(4*p + 6*b)
            assert n % p == r and isqrt(n) % 2 == b
print(cases, "schedules checked exhaustively and 1,001,000 phase witnesses verified")
