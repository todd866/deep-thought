# What does knowing the age of a record buy?

For the [coupled phase model](PHASE_MEMORY.md), two registers receive
arbitrary shared drift and separate errors bounded by 0.01. The observer
reads both final registers exactly. The question is whether these numbers
determine the last three input bits across all admissible histories.

| Information available at readout | Earliest guarantee for all later writes |
| --- | ---: |
| Final pair and exact write count | 11 |
| Final pair alone, after a guaranteed warm-up | 16 |

[UnclockedMemory.lean](UnclockedMemory.lean) proves the second threshold.
A history of twelve zeros then 111 and one of seventeen ones then 011 can
both give the pair (0.94, −0.94). Each length separately admits reliable
recovery. Confusing their ages makes the last three bits ambiguous.

After at least sixteen writes, a single formula works across all ages.
Let z = (x−y)/2. Compute

    floor((27z + 11/20)/2).

Its three base-three digits, padded with zeros, are the latest bits
in newest-first order. The proof bounds the earlier contributions and
all allowed errors. This decoder does not announce when warm-up ends.
That lower bound on age is part of the guarantee.

## Triggering a write from relative phase

Start at gain r = (1−cos(θ₊−θ₋))/2 = 0.01. Store the last registration
level r and trigger the next write when the gain reaches 2r/(1+r).
The odds r/(1−r) double. No elapsed time enters this rule.

For the specified trajectory Lean proves that each target is crossed
exactly once, a unit of the original parameter later. Any increasing
bijection of the real time parameter preserves the sequence of crossings.
This is a reparameterisation of the same path. The equations still
assume an ordered evolution, and the trigger implements an internal
clock. Exact gain comparisons become progressively more demanding as
the gain approaches one. The model includes noise on the registers only.
It does not derive physical time or a finite-precision event detector.

Run `sh atlas/check-unclocked-memory.sh` for twelve Lean theorems and
`sh atlas/check-tests.sh -p test_unclocked_memory.py` for four rational checks.
