# Before an ordered path exists

The [fluid clock test](CONCENTRATION.md#reconstructing-time-from-change)
starts with an ordered path and physical rate laws. It tests whether
two observables agree on duration. To ask where order comes from,
remove the path, rates, step counter and initial state.

## An undirected example

Take three configurations A — B — C. Each can be compared with itself
and its neighbours. The resulting sets are {A,B}, {A,B,C}, {B,C}.
Under strict inclusion both endpoints point toward B. Neither endpoint
precedes the other. The drawing can be reflected or relabelled without
changing this conclusion. All three configurations were given together.

This gives a relation of containment. To read it as a history we would
need evidence that these sets encode retained facts and a mechanism
selecting which compatible configurations belong to one history.
No elapsed duration follows from inclusion.

## What could be smuggled in

* Exchanging A and C preserves the whole graph. Any asymmetric rule
  invariant under that exchange must leave the two incomparable.
* Complementing every set reverses inclusion. Treating compatibility
  or exclusion as evidence gives opposite directions on identical data.
* Any reflexive transitive relation p can be reproduced by assigning
  x the facts {f | p(f,x)}. A perfect fit obtained by learning these
  facts from a supplied chronology has no independent explanatory force.
* Equal records allow distinct configurations. This is an ambiguity in
  observation. Claiming that one actually changes into another requires
  a separate rule for change.

[Clockless.lean](Clockless.lean) proves the symmetry obstruction, equal
record criterion, arbitrary preorder encoding, reversal, invariance
under graph relabelling and the three-state example using only Init.

## A test for the oscillator programme

Define compatibility using simultaneous phase relations before exposing
any chronology. Specify independently what makes a physical trace
readable and which trace values count as evidence. Compare the two
inclusion directions against held-out records of which traces persist.
Report incomparable pairs and reversals. If both directions fit equally
well, the experiment has supplied no arrow. Even a successful prediction
would still leave duration and the emergence of a spacetime metric open.
