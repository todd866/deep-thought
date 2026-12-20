# Permanent writing and hidden recurrence

Suppose a continuous reversible system has a controller and a memory bank.
The bank starts in one state, changes, then stays exactly in a different
state from T onwards. Pick any instant s after completion.

**There is an open neighbourhood of the controller state at s that the
controller eventually avoids forever.** This holds for arbitrary controller
dimension. The bank need only have closed singleton sets.

To see why, rewind by s. At the chosen instant that recovers the old bank.
At any sufficiently late instant the same rewind still leaves the new bank.
Continuity makes this distinction persist in a neighbourhood of the chosen
controller state, since the bank is identical in both cases. This is
`excludesReturn` in [MomentControl.lean](MomentControl.lean).

Consequently a finite controller cannot support such a permanent change
in a closed reversible system. Sampling at infinitely many later integer
times would repeat at least one controller state infinitely often. An
infinite controller can be bounded and nonrecurrent, so this argument
does not require unbounded energy or infinitely many spatial dimensions.

## A construction with one real control coordinate

Place a finite list of [exchange pulses](MOMENT_EXCHANGE.md) along a line.
Each occupies one unit interval. Within a zone the selected pair rotates
through half a turn. All preceding pulses are complete and all subsequent
ones are inactive. Write S(r) for the resulting transformation at position r.
For elapsed parameter t the autonomous evolution is

    (r, x) ↦ (r+t, S(r+t) S(r)⁻¹ x).

Lean verifies joint continuity, composition, reversal and conservation of
the vector sum of the bank. Starting before the first zone, any desired
permutation can be programmed. Distinct scalar labels remain separated
in the plane. After the final zone the entire bank holds the answer
indefinitely while the controller keeps moving. The controller coordinate
is excluded from the collective measurement.

This construction assumes a clock, a fixed sequence of zones and exact
dynamics. It removes external switching during a run. It does not explain
the origin of the clock or the program. The obstruction requires exact
permanent retention of the specified bank state. A persistent binary
reading of a fluctuating bank is a different condition. Any unobserved
degrees of freedom must be included in the controller for the argument
to apply to that split.

Run `sh atlas/check-moment-control.sh` for Lean and the axiom audit.
