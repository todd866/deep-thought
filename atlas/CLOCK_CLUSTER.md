# One more required tick forces a clock pattern

Use the [stationary clock test](CLOCK_STARTS.md). A successful start means
that a fixed display reads each age from 0 through N within e ticks, with
no reset or subtraction of an initial reading. Put w = 2e+1 and L = N+w.
For N ≥ w the largest start probability is w/L.

At saturation the binary start indicator repeats with period L almost
surely. The possible patterns change sharply at N = w.

| Tolerance e | Horizon N | Period window L | Optimal labelled start patterns |
|---:|---:|---:|---:|
| 3 | 7 | 14 | 128 |
| 3 | 8 | 15 | 15 |
| 10 | 21 | 42 | 2,097,152 |
| 10 | 22 | 43 | 43 |

These counts include rotations. The horizon changes between rows.
They count possible patterns across systems and phases, not entropy
produced along a trajectory.

## N = w

Every opposite pair of positions must contain exactly one start. All
2^w choices work. Choose any w bits, append their complement in the
same order, then repeat. Display e at a start and e+1 elsewhere. At age
zero only e works. At age w only e+1 works. At all intermediate ages
both readings work. Thus a two-state alternating display can reach the
bound for every e, since w is odd. The construction also works on a
uniformly sampled reversible ring of length 2w.

## N > w

Every optimal pattern is one run of w starts and one run of N misses.
It has least period L because there is exactly one transition from
success to failure per window. The rotating example in ClockStarts
realises all L choices of initial phase.

To see the constraint, anchor at the last start before a miss. Two
starts cannot be w through N steps apart. In a full window from the
anchor the only candidate slots are i or N+i for 0 ≤ i < w. At most
one member of a pair can occur, so each slot is filled. Slot zero uses
zero. Since position one misses, slot one must use N+1 if it exists.
Once a slot uses its late position, the next cannot use its early one.
Their separation would be N−1, now forbidden. This forces all remaining
slots late. The argument also covers w = 1, with no remaining slots.

There is display rigidity too. Relative to the first start in a run,
at offsets 2e through N the reading must equal offset minus e. The first
start supplies a lower bound and the last supplies the identical upper
bound. For N = 1,000 and e = 2, this fixes 997 of 1,005 readings per
period. The other readings need not be periodic. A successful start
depends on future readings, so access to the live display alone does
not automatically identify that event in real time.

[ClockCluster.lean](ClockCluster.lean) verifies the stationary window
equality, the anchored shape and forced readings, the opposite-pair
criterion and arbitrary binary construction. The pattern counts and
least periods are counting consequences. The existing stationary
periodicity theorem extends the window classification along an orbit.
No independence, energy model or irreversibility is assumed. The result
constrains a clock with a given update order. It does not derive that order.

Run atlas/check-clock-cluster.sh and python3 -B atlas/test_clock_cluster.py.
The tests enumerate 77,709 candidate subsets for w = 1,3,5,7 and horizons
w through w+4, then check the actual displays for every admissible pattern.

[Reading the clock](CLOCK_READOUT.md) proves the exact worst-case sample count for recovering phase from the display.
