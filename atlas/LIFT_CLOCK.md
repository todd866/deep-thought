# Exactly n memory states for a collective phase

[Lean proof](LiftClock.lean) · [Snapshot obstruction](ANONYMOUS_CLOCK.md)

Measure angles in turns. The visible state is the vector of phases modulo
one. The history supplies a real, unwrapped angle for each rotor. A clock
must treat the n rotors interchangeably and advance by t when every lifted
angle advances by t. We count extra discrete memory states assuming the
exact visible vector is free.

## Why every such clock needs at least n states

Start at 0, 1/n, …, (n−1)/n. Give the first j rotors one whole turn each.
Every labelled phase ends where it began. Yet the resulting real angles
are a permutation of the starting angles shifted by j/n. The two clock
laws force the answer to advance by j/n. These n answers require n
different memory states even if the eventual decoder sees every label.
No continuity assumption enters this bound.

## A clock that reaches the bound

Average the lifted angles and reduce the answer modulo one. For each
visible phase fix one real representative. Store the sum of the integer
differences between lifts and representatives, modulo n. The representative
mean plus this residue divided by n recovers the answer. The advance
theorem updates the residue from the old residue, visible phases and
incoming real increments. Wrapped snapshots alone cannot supply those
increments if a whole turn occurred unseen.

## Reusable operation

After the write, apply any identical vector of subsequent displacements
to the different preparations. Their mean clocks still differ by j/n.
For two rotors the starting lifts (0, ½) and (1, ½) have identical visible
angles and means ¼ and ¾. A common input shift of 0 or ½ therefore gives
identity or NOT relative to a fixed quarter-turn reference. This is a
persistent phase offset in the model. It establishes neither a physical
storage mechanism nor universal programmability.

A full turn of one rotor can leave a trace even at later synchrony.
The lifted mean then need not agree with the visible consensus. Requiring
agreement after every such history would be a further condition.

Run atlas/check-lift-clock.sh for the Lean and axiom checks.
