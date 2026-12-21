# A program that keeps moving

At the [visible trigger](PHASE_TRIGGER.md), embed each of the eight real
amplitudes xᵢ as a planar vector (xᵢ,0). This extension adds one real
coordinate per carrier. Selectively turning carriers through π writes
a sign pattern. These continuous pulses commute with a common rotation,
and repeating the completed pulse restores the original pattern.

## What survives motion

Let each carrier rotate at the same arbitrary angular frequency ω.
The dot product of neighbours is constant even as every nonzero
carrier moves. It is also the sum of two [ring contrasts](PHASE_RING_READ.md),
one for each component. No absolute phase reference is required.

For a chosen neighbour pair the [controller](PHASE_CONTROL.md) uses that
dot product to set the rotation rate of a separate data pair. The
combined motion composes by addition of elapsed times, has identity
at zero and preserves total squared amplitude. Negative time gives
the inverse. A unit interval implements the selected identity or
half-turn while the memory continues to rotate. Execution duration
still matters even though the starting phase is immaterial.

The 256 sign masks give the same 128 relative-sign classes as before.
The pulse is an externally specified reversible toggle relative to
the starting pattern. It does not overwrite an unknown pattern.

## Which errors matter

A fixed relative offset Δ between neighbouring carriers multiplies
their contrast by cos Δ. At a successful trigger the original magnitude
is at least 1/256. The intended operation is exact when cos Δ ≥ 3/4
and additive control error is at most 1/1024 in magnitude. This is
a sufficient tolerance, about 41.4 degrees around alignment. With
no relative offset the error allowance is 1/512.

The autonomous flow assumes a fixed address, frequency and error
per operation. Common frequency is supplied. The proof does not derive
entrainment, resistance to accumulating frequency drift, a physical
drive for the pulses or an energetic cost of control.

Run `atlas/check-phase-moving.sh` for [PhaseMoving.lean](PhaseMoving.lean).
