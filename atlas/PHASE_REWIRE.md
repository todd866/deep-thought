# Rewiring determines the capacity of a collective record

Consider the [pairwise latch](PHASE_PAIR_LATCH.md). At each round the
wiring may be any permutation from a fixed family. Draw an undirected
edge between two drivers if one can take its signal from the other
under any allowed wiring. Keep isolated drivers as singletons.

**A function of the current column survives every allowed round on
every input exactly when it depends only on the parity of each connected
component of this graph.**

The function can be nonlinear and have an arbitrary output type. With
c components there are 2^c possible parity patterns. Each is attainable
by setting one bit per component. Thus c independent bits can persist.

For example, suppose the only possible exchanges are between A and B
or between B and C, with the third driver feeding back to itself. Each
wiring separately has two loops. The union connects all three drivers.
The only nonconstant Boolean readings preserved by both wirings are
total parity and its complement.

## Why higher-order readings cannot add another bit

Any pattern of current bits can coexist with a change signal at just
one driver. This produces a simultaneous flip at the two ends of an
edge. An invariant must ignore such flips. Chaining these identities
along a path moves a flip between any two members of a component.
Intermediate flips cancel in pairs. Consequently every column gives the
same reading as one with its parity collected at a representative of
each component. Conversely, the update preserves those totals.

This classifies readouts of **current bits** that are invariant after
each round. It does not constrain a decoder with its own memory, a
readout of entire hidden histories, or a quantity required to return
only after a specified sequence of rounds. The algebraic flip argument
compares possible inputs and makes no reachability claim for one orbit.

[Lean proofs](PhaseRewire.lean) · Run `sh atlas/check-phase-rewire.sh`.
The test `python3 -B -m unittest atlas.test_phase_rewire` checks all
16,384 pairs of wiring families and Boolean truth tables on three drivers.

## Extension to complete two-sided histories

[PhaseFullMemory.lean](PhaseFullMemory.lean) removes the current-column
restriction for continuous readouts. Choose a nonempty family of
permutation wirings. A readout can use both real coordinates of every
encoded driver. Together these coordinates distinguish every bit of
every two-sided history. Continuity is required only on the set of
encoded populations, and the output can lie in any metric space.

The theorem `fullClassification` proves that such a readout survives
every allowed round on every input if and only if it depends only on
the current parity totals of the connected components. These totals
are themselves continuous on the encoded set since the current bits
have a uniform threshold margin. Thus access to arbitrarily distant
bits adds no continuously readable permanent labels.

Take two populations with the same current column. Form a third by
taking the first population's future and the second's past. Repeat
any one allowed wiring. After k forward rounds the third agrees with
the first on columns −k through k. After k inverse rounds it agrees
with the second on the same window. The distance in each comparison
is at most 1/(8 · 63^k) in the maximum norm. Uniform continuity on the
compact encoded set forces equal invariant readings. The classification
for current columns then applies.

This concerns a fixed function of the encoded state. An observer with
an extra writable register could keep its own copy of a previous value.
The theorem also leaves discontinuous invariants unrestricted.

Run `sh atlas/check-phase-full-memory.sh` for the proofs. The independent
test `python3 -B -m unittest atlas.test_phase_full_memory` computes the
invariant classes of short windows by enumerating every possible new
incoming column at each step.

## What if we observe only at the end of a cycle?

Choose any nonempty finite schedule of permutation wirings, allowing
repetitions. Suppose a fixed continuous readout of the encoded population
returns to its original value after the entire schedule **for every
initial history**. Then each individual round preserves that readout
for every history. The converse holds by composition.

Consequently, the same component parities classify the readings even
with this weaker observation requirement. Rearranging the schedule or
repeating some stages leaves that classification unchanged. Individual
orbits may still have periodic readings. The theorem concerns a return
law valid across the whole state space.

The key step is to cut the schedule into a prefix A and a suffix B.
For an invariant f, the functions f after B and f after inverse A agree.
The first ignores changes strictly in the past and the second ignores
changes strictly in the future. To see why, repeat the full schedule
forward or backward. Agreement expands by at least one column each
round and continuity forces the readings together. Now replace the
future by repetitions of the current column, then replace the past.
Every round fixes this constant history. This proves that B preserves
f. Comparing successive suffixes isolates each individual round.

[PhaseStrobe.lean](PhaseStrobe.lean) formalises this argument in
`suffix`, `rounds` and `classification`. Run `sh atlas/check-phase-strobe.sh`.
The independent test `python3 -B -m unittest atlas.test_phase_strobe`
checks all 44 schedules of length three on two drivers or length two
on three drivers, using three-column observations and all continuations.
