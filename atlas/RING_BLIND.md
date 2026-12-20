# One extra measurement before the first update

Consider the [local averaging rule](RING_RELAX.md) with identical
targets and winding in two runs. Every site reports its phase modulo
a turn at every step, starting at step zero. The [delay result](RING_DELAY.md)
left a question open for even rings. Which distinct initial states can
give the same complete record?

## Complete classification

Write d for the difference of the two lifted vertex profiles in full
turns. Identical histories occur exactly when d alternates between two
integers A and B of the same parity. This includes A = B. On odd rings
periodicity forces A = B. On even rings the first average leaves only
the common whole-turn offset (A+B)/2. The alternating part vanishes.

For example, the differences (1,−1,1,−1) vanish in one step. The
differences (1,0,1,0) also become constant, but the resulting half
turn is observable. Both period two and the parity condition matter.

A finite bound suffices if the spread of the initial lifts is bounded.
For any constant c in turns let E = Σᵢ(dᵢ − c)². If observations match
through step n with n > E, they match forever. A common offset can be
removed by choosing c to be the mean. This is a sufficient bound.

The proof uses two facts. A finite periodic profile can average to
a period-two profile only if it already had period two. Otherwise a
nonzero adjacent difference remains. When successive records agree,
each such difference is an even integer in turns. The sum of squares
therefore drops by at least one per update. It cannot do this forever.

## A measurement that distinguishes the hidden alternatives

At step zero read x₀ + a(x₁ − x₀) modulo one turn. The instrument must
mix the **lifted** phases before wrapping. Combining two already wrapped
readings cannot recover the missing turns. After the first update the
alternating part is gone.

* An exact irrational weight distinguishes all remaining alternatives
  up to a common whole-turn offset. This is an ideal precision result.
* For a rational weight p/q, alternating +q and −q turns escapes detection.
* If the candidate edge differences satisfy |A−B| ≤ 2K turns, take
  a = 1/(2(K+1)). Any surviving nonconstant alternative gives a circular
  separation of at least 1/(K+1) turns. This is a pairwise bound on
  candidate profiles. The ordinary history is assumed exact.

For K = 1, a quarter-weight measurement separates the alternatives by
180°. For K = 9, a twentieth-weight measurement guarantees 36°.
With error on both candidate readings, their individual error radii
must each be strictly below half the separation to ensure disjoint
windows. This calculation does not account for uncertainty in the weight.

## Checks

[Lean proof](RingBlind.lean) gives the finite bound in `budget` and
`cutoff`, the exact classification in `classify`, and the measurement
results in `resolve`, `rationalBlind` and `boundedProbe`. The source
measures phase in half turns, so the squared discrepancy is 4E.
Run `sh atlas/check-ring-blind.sh` and `python3 -B atlas/check_ring_blind.py`.
The latter enumerates 19,530 integer profiles on one to six sites and
checks the rational separation for 64 bounds. This describes a specified
synchronous mathematical model. No physical phase mixer is assumed to exist.
