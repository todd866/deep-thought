# The memory cost of an exact reversible comparison

Suppose B ≥ 1 binary readings arrive in order with known expected bits.
The verifier decides whether at most e readings differ, for a fixed
0 ≤ e < B. It must be correct on every input word. At each reading the
update may depend on the index and input bit, but for each fixed choice
it must be injective on internal states. No other storage can absorb
discarded information.

**The exact minimum is B+1 states, or ceil(log₂(B+1)) bits.**
This applies even for e = 0. An irreversible verifier for that case
can merge all failures into a single rejecting state. A reversible
verifier can count mismatches modulo B+1, then compare once at the end.
No machine-independent heat or energy cost follows from the state count.

## Why the reachable set grows

Let S be the states reachable before the last reading. Let z and o
be the updates on a match and mismatch, respectively. Because both
updates are injective, z(S) and o(S) each have size |S|. At any state
in S a final mismatch cannot improve acceptance over a final match.
Some reachable history has exactly e mismatches and hence its two
outcomes differ. The number of accepting states in z(S) is therefore
strictly greater than in o(S). The union has at least |S|+1 states.

Fixing the last reading to match leaves the same nonconstant threshold
problem on B−1 readings if e < B−1. Otherwise fix the last reading to
mismatch, leaving threshold e−1, provided B > 1. The one-reading case
starts with at least one state. Induction gives the lower bound.
The argument never presumes that a state uniquely determines the count.

[Lean](ReversibleRead.lean) checks the cardinality argument, reachability
of each weight and the lower bound in `thresholdWidth`. The machine
interface permits time-dependent injections and a relation between
states and mismatch counts. The modular construction is implemented
and tested in Python.

## A clock and comparator together

[Observer](reversible_read.py) uses the [sparse schedule](DYADIC_PROBES.md)
over T = floor(5S/3) steps to compare against the known dyadic target.
Its internal phase advances modulo T, starting at zero. A fixed lookup
table associates each active phase with its expected bit. The observer
adds one modulo B+1 on a mismatch, where B counts active phases. At the
first wrap it reports whether the count is zero. Every eligible cycle
has an opposite-bit witness, so none can pass. The reversible state
update uses no transcript. Its inverse steps back the phase and subtracts
the same mismatch, requiring the same input again.

At S = 393,216 the experiment takes 655,360 steps and 1,779 readings.
The comparator needs 1,780 states (11 bits) for general exact comparison.
The phase uses 20 bits. The product construction uses 1,166,540,800
states, encodable in 31 bits, excluding fixed program data and the
source. Its table holds 1,779 phase and expected-bit entries. The test
uses a shared step and an initial phase. A wrap is a decision event.
There is no automatic erasure or independent restart on the next cycle.

## Scope

The verifier bound requires correctness on arbitrary transcripts. A
special-purpose test promised only the target or a rate-one-third cycle
might use fewer states. The product construction is an upper bound for
that problem. The [periodic mask](DYADIC_MASK.md) has its own state
budget. A repeated schedule phase need not predict the same target bit
on later visits, so multiplying its state count by B+1 alone would not
justify an integrated implementation.

[Tests](test_reversible_read.py) enumerate the reachable weight sets for
all pairs of input permutations through four readings, up to relabelling
each layer, and check that every smaller width fails every nonconstant
threshold. They also reverse the modular count and run the integrated
observer on the target and periodic examples.

[Limited verifier memory](MERGE_READ.md) gives the optimal schedule of
state merges when a fully reversible comparison cannot fit.
