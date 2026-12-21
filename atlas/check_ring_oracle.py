"""Exact signed-real example with nonzero baseline, delays and repeated edits."""
from fractions import Fraction as Q
from itertools import product
from check_ring_bath import mix

sites = range(20, 65, 9)
checks = 0
for word in product(range(2), repeat=5):
    signal = {i+h: (-1)**h for i, bit in zip(sites, word) if bit for h in range(9)}
    for _ in range(8):
        signal = mix(signal, {})[1]
    ref = {i: Q(i, 7) for i in sites}
    x = {i: signal.get(i, 0) + ref.get(i, 0) for i in signal.keys() | ref.keys()}
    archive, baseline = [], []
    for _ in range(8):
        x, detail = mix(x, {})
        ref, background = mix(ref, {})
        archive.insert(0, detail)
        baseline.insert(0, background)
    bits = list(word)
    undo = [row.copy() for row in archive]
    for delay, target in enumerate([2, 0, 4, 1, 3, 3, 1, 4, 0, 2]):
        def delta(i):
            return sum(archive[delay+j].get(i, 0) - baseline[j].get(i, 0) for j in range(8))

        address = sites[target]
        row = archive[delay]
        row[address] = row.get(address, 0) + 1 - 2*delta(address)
        bits[target] ^= 1
        for i, bit in zip(sites, bits):
            for error, probe in product([Q(-126, 256), Q(126, 256)], [0, 1]):
                out = probe ^ (delta(i) + error > Q(1, 2))
                assert out == (probe ^ bit)
                checks += 1
        x, detail = mix(x, {})
        archive.insert(0, detail)
    assert all(archive[10+j].get(i, 0) == undo[j].get(i, 0) for j in range(8) for i in sites)
print(checks, "noisy probe checks passed, including full restoration.")
