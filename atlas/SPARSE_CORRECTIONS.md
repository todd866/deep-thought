# Exact replay with sparse corrections

An eight-state receiver reproduces all 513 triples of the [dyadic
clock](DYADIC_REPLAY.md) using nine timed pulses. Nine is optimal even
if an intervention can put the receiver into any of its eight states.

## What is counted

The receiver has a fixed initial state, a fixed output per state and a
fixed default update. Charge one intervention for each transition whose
destination differs from that default. Output is read before the update.
There is no external time index at the receiver. A sender can choose
when to intervene. Silence is observable on each step. Counting pulses
does not measure Shannon information, clock synchronisation, the sender's
memory or physical energy. The sparse schedule still uses an external source.

## Reversible construction

Use the latest triple as the state. The default update is the
[online forecast](ONLINE_CLOCK.md). On a pulse, flip its first two
output bits. Both choices are permutations and both advance the clock
parity identically. Send a pulse at each positive power of two. Through
transition 511 these are 1, 2, 4, 8, 16, 32, 64, 128 and 256. The sender
can also trigger on a change in the first register if the new value
arrives before the receiver must output it. Real-time latency is excluded.

## Why corrections must arrive near changes

Let M be the number of states and a a power of two at least M. A
correction must occur on a transition in [2a−M+1, 2a]. Otherwise the
M+1 states from 2a−M+1 through 2a+1 include a repeat. Propagate that
repeat until its later endpoint reaches 2a+1. The earlier endpoint
still lies in the preceding constant run of the first bit. The outputs
must agree and disagree there. This argument allows every prior
correction to depend on the entire future.

## Eight states give an exact optimum

All eight output triples occur at indices 5 through 12. Thus equal
outputs force equal states in any exact eight-state receiver. In each
of these six disjoint pairs, the outputs agree and their successors
differ, so at least one transition in each pair must be forced.

    (1,9)  (2,6)  (4,0)  (8,20)  (16,12)  (32,28)

This accounts for six corrections through transition 32. The deadline
then forces one more in each of [57,64], [121,128] and [249,256].
More generally, through transition H inclusive for H ≥ 32, the optimum
is 1 + floor(log₂ H). The construction attains it with a fixed gate.

[Lean](SparseCorrections.lean) checks the reversible update, exact
tracking, event count, deadline, cumulative bound and two-successor
obstruction. The six-pair argument combines these with the finite
[checks](test_sparse_corrections.py). For 512 transitions those tests
also optimise each default destination independently and enumerate
all 40,320 permutation updates. The default forecast is uniquely optimal
at this horizon after identifying states with output triples.

Run atlas/check-sparse-corrections.sh and python3 -B atlas/test_sparse_corrections.py.
