# When a clock can have a last event

[Lean](GapBoundary.lean) · [The earlier phase model](EVENT_PHASE.md)

The earlier construction allows arbitrarily many hidden turns between
events. Its natural-number winding coordinate is unrestricted, and its
tape with discrete winding coordinates is noncompact. What changes in a
compact model?

## A condition on the possible histories

Let T be a homeomorphism of a compact state space X. The detector reads
one at states in E and zero elsewhere. Assume E is clopen, so both
answers are locally stable. A gap d is a positive number of updates
between consecutive ones. Let R be the subset of E that ever registers
again, with no deadline imposed.

**Finite gaps are unbounded exactly when R is not closed.** Consequently,
if every registration has a successor, there is a common finite upper
bound on the wait. The theorem requires no bound on the number of
coordinates and no probability distribution.

For bounded gaps R is a finite union of closed sets specified by finite
patterns. In the other direction, mark three states in a long gap, its
start, an interior point far from both ends, and its end. Take the nested
closures of these triples as the required distances increase. Compactness
gives a common limit triple. Stability of finite readings implies

* The first state registers now and never again.
* The middle state never registers, forwards or backwards.
* The last state registers now with no prior registration.

These are three limiting histories. No one finite excursion has these
properties. The first state is in the closure of R but outside it.
Every discrete observation continuous at this triple has exactly the
same answer on some triple drawn from a single arbitrarily long finite
gap. The same limit triple works for every such observation.

## A periodic witness

On the compact space of bilateral binary tapes, shift by one and read the
central bit. Put a one at every multiple of n. For every positive n the
full state repeats after n steps and the first return is exactly n.
As n grows these tapes converge to one with a single pulse at zero.
Every discrete reader continuous at the single pulse gives the same
answer on **all sufficiently long** members of this periodic family.
This includes readers examining a fixed finite window of past and future.
A reader can wait to witness a return, but cannot certify the last pulse
by a locally stable decision on this family.

## Scope for physics

An infinite wait here concerns a particular detector. The reversible
dynamics continue. The theorem concerns possible states, with no claim
that a trajectory reaches a limiting state or that such states have
positive probability. In a connected space a continuous binary detector
is constant. A sharp threshold or a thin crossing section generally
violates the clopen hypothesis. A proposed physical application must
justify stability on the actual sampled state space. The microscopic
ordering remains part of the model.

Run `atlas/check-gap-boundary.sh` for 13 public statements and the axiom audit.
