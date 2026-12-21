# How close can backups get to opposite phases?

The single-message collapse in [HarmonicBackup](HARMONIC_BACKUP.md) depends
on insisting on a full half-turn separation. A tiny relaxation can restore
a protected bit. Here the two candidate input phases are 0 and x without
loss of generality. Each channel i = 0,…,d reads 2^i times the input mod 1.

For any s lost channels, 1 ≤ s ≤ d, put g = floor(d/s) and N = 2^g.
The largest guaranteed surviving separation (in turns) is

    R = N / (2(N+1)) = 1/2 − 1/(2(N+1)).

At least s+1 channels must meet the desired separation. Otherwise the
adversary can remove them all. The best surviving channel suffices.

| Losses out of six | Best separation | Error per reading must be below |
|---|---|---|
| 1 | 16/33 | 8/33 |
| 2 | 2/5 | 1/5 |
| 3, 4 or 5 | 1/3 | 1/6 |

For one loss choose x = 16/33. Channels 1 and 32 (harmonic orders)
report 16/33 and 17/33 for the second message. Both are 16/33 away
from zero on the circle. They are **not** a half-turn from each other.

## Why this is sharp

Among s+1 ordered witnesses two consecutive indices differ by at most g.
If the lower phase is within δ of the half-turn, an even multiplier m
puts its image within mδ of zero. To separate both by r requires
r ≤ m(1/2−r). Here m ≤ N. Conversely use every g-th index starting at
zero. Multiplying R by N gives −R modulo one. All s+1 witnesses alternate
between two offsets at the same distance from zero.

Lean's Protect and Reliable use increasing witness indices. A finite
ordered list extends strictly by counting on after its final entry.
The ambiguity lemma uses the midpoint of the shorter arc. At equality
the two closed error balls touch, so the error bound is strict.
Errors are arbitrary per-channel offsets applied **after** multiplication.
With independent choices of allowed offsets a common reading in each
channel gives a common vector. No probability distribution is assumed.

This is a two-message result. It does not compute the whole noisy code
capacity, and it does not address jitter of the input oscillator. Higher
orders amplify that jitter. Increasing d also requires exponentially higher
maximum frequency. The approach to a half-turn trades bandwidth for margin.

Run atlas/check-harmonic-slack.sh for the eight Lean theorems and axiom
audit. The independent test in atlas/test_harmonic_slack.py checks every
breakpoint of the sorted triangle waves for d = 1,…,10. The order statistic
is linear between successive breakpoints, so one endpoint attains a maximum.
