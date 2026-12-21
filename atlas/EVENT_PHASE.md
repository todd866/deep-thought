# Exact timing without a stable decoder

[Lean proofs](EventPhase.lean) · [Earlier return budget](RETURN_BUDGET.md)

A detector registers a crossing. A second oscillator has k discrete phases
and advances by one on every microscopic update. It is read only at crossings.
For example, a change from phase 1 to phase 3 on a four-phase oscillator
is compatible with gaps of 2, 6, 10, … updates. No stopwatch appears in the
readout. A shared update rule and ordered, consecutive crossings are assumed.

## One autonomous reversible system

Take a permutation F on any space X, with a nonnegative integer r(x).
At x advance through positions 0 to r(x), then move to (F x, 0).
To undo the boundary step go to the last position above the predecessor.
The reference oscillator advances even at the boundary. Lean constructs
the joint permutation, proves there is no intermediate crossing and
identifies the phase sequence with actual iterates at the crossing times.

For a concrete X take a bilateral tape of pairs (a,u), where a is a
residue modulo k and u is a natural number. F shifts the tape. The gap
is 1 + a.val + k u. All symbols are in the initial condition. Consecutive
phases recover a by subtraction modulo k, with a further subtraction of
one for the boundary step.

Every prescribed forward phase history p is realised by choosing
aₙ = pₙ₊₁ − pₙ − 1. Every sequence of uₙ is still possible. The map from
these sequences into tapes realising p is a topological embedding, with
continuous left inverse given by projection. Thus the hidden choices
include a copy of Baire space with its product topology. They modify
future gaps, even if the entire future phase trace is known. The tape
supplies this freedom explicitly. Baire space is zero-dimensional in
the topological sense, despite its countable family of independent entries.

## Identifiability versus continuity

For any finite collection of positive periods, adding multiples of their
product to r leaves all event phase traces unchanged. For an unbounded
collection, exact agreement forces equality of every traversed gap.
One period larger than both proposed gaps would distinguish them.
Primality is unnecessary.

For the bank of all positive integer periods, let R(n) list every residue
of n. The product topology models access to finitely many coordinates per
observation. R(n + j!) converges to R(n), since every fixed period divides
j! eventually. Yet the candidate counts diverge. Lean proves that every
exact natural-number decoder defined on the whole bank is discontinuous
at every valid reading. The same sequence lies entirely in the valid
image, so restricting to valid inputs cannot restore continuity there.

A known finite maximum gap removes this obstruction. The result concerns
unbounded counts and exact recovery. It combines standard suspension,
modular arithmetic and product topology arguments. It assumes discrete
microscopic order, a synchronised reference and lossless event sampling.
It supplies no mechanism for the origin of that order or irreversible
storage of the readings.

Run `atlas/check-event-phase.sh` for the 18-statement axiom audit.
