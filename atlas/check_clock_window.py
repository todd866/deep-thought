"""Enumerate every starting phase of small odd banks with exact integer losses."""
from math import lcm

cases = 0
for d in range(1, 6):
    channels = range(1, d + 1)
    scale = lcm(*channels)
    cycle = lcm(*(2*j+1 for j in channels))
    loss = [sum(4*(scale//j) for j in channels if n % (2*j+1) == 0)
            for n in range(1, cycle+1)]
    prefix = [0]
    for x in loss * 3:
        prefix.append(prefix[-1]+x)
    for width in sorted(set(range(1, min(33, 2*cycle+1))) | {cycle-1, cycle, cycle+1, 2*cycle}):
        expected = sum(4*(scale//j)*(1+(width-1)//(2*j+1)) for j in channels)
        assert prefix[cycle-1+width]-prefix[cycle-1] == expected
        assert max(prefix[s+width]-prefix[s] for s in range(cycle)) == expected
        cases += cycle
print(cases, "starting phases and widths checked")
