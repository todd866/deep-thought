# Sharing the timing of a reversible write

A fixed source word has M possible values. A visible reader may start
at any word. All hidden memory starts in one designated blank state.
A single permutation must show the source word at steps 1 through L
for every initial reader, without changing the source. There is no
external gate schedule. For positive L the minimum number of hidden
states is exactly

    W(M,L) = 1 + (M−1)L.

For a k-bit word take M = 2^k. With a uniform reference on all source,
reader and hidden configurations and independently uniform initial
source and reader, preparing a single blank costs log₂ W bits of
relative entropy. This includes the timer and storage of the old word.

| Bits held for 1024 steps | Separate devices | One device |
| ---: | ---: | ---: |
| 1 | 10.001 | 10.001 |
| 2 | 20.003 | 11.585 |
| 8 | 80.011 | 17.994 |
| 100 | 1000.141 | ≈110 |

The entries are logarithms of state counts. Physical binary capacities
would need rounding up. Separate devices have independent reversible
updates, private blank memories and a product reference. The joint
device can act on the whole word at once. The [controller bound](RECORD_CONTROL.md)
also gives the joint lower bound for reference-preserving control from
independent preparation under its stated success and match conditions.

## Why this is exact

Fix a source. Identify the visible offset with the reader minus the
source in a finite abelian group, for instance bitwise XOR. Take all L
successive outputs from each nonzero offset started blank, and only
the last output from the zero offset. Each visible output is zero.
They must all differ internally. Equal-time collisions contradict
invertibility. If two times differ, reversing by the smaller time
returns the shorter path to its initial offset while the longer path
still shows zero. The shorter path must have started wrong because
we included the initially correct path only at the last time.

One hidden blank plus pairs (nonzero old offset, phase modulo L) suffice.
Increment the phase of every nonblank state. Then interchange each
wrong blank start with the correct display carrying that offset at
phase zero. These disjoint swaps after rotation give a permutation on
the entire state space. The correct blank stays fixed. Every wrong
blank start displays the source for L steps and returns to its full
initial state at L+1. The source remains available throughout.

For two alphabets of sizes a and b the exact state saving is

    W(a,L) W(b,L) − W(ab,L) = (a−1)(b−1)L(L−1).

The saving is strict for nontrivial alphabets and L > 1. With k bits
the joint cost is at most k + log₂ L. The old data still need storage.
Only the timing of the simultaneous writes is shared.

## Limits

This is a state count and an initial distribution calculation. For a
flat energy landscape the corresponding preparation free energy is
k_B T ln(2) times the number of bits. The construction assumes global
access to a word. It provides no gate complexity, locality, power or
dissipation guarantee. Returning to blank restores the old reader too.
Sequential writes with retained outputs and independently chosen
deadlines are separate problems.

[Lean](RecordBatch.lean) verifies the collision bound, construction,
exact reset and repetition, state counts and logarithmic comparison.
[Tests](test_record_batch.py) enumerate the full transition for selected
sizes, search small permutations for lower-capacity alternatives and
check the scaling. Run `atlas/check-record-batch.sh` and
`python3 -B -m unittest atlas/test_record_batch.py`.
