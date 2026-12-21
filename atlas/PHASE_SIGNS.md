# What the entire visible history misses

For eight labelled hidden coordinates with unit speed limits and a
visible speed limit of 3, every admissible family has a checkpoint
where **all eight hidden magnitudes are at least 1/8**. This rules out
an inactive coordinate at that instant even though the earlier
[mean error estimate](PHASE_NEAR_LOCK.md) allowed individual outliers.

Keep the entire visible response fixed, across every time and every
requested rotation. Independently reverse the signs of any of the
eight hidden trajectories. All 256 variants satisfy the same speed
bounds, continuity, endpoints and conservation equation. At the same
checkpoint, every pair differs by at least 1/4 in some coordinate.

Consequently any extra record that permits reconstruction of all
labelled hidden coordinates with absolute error strictly below 1/8
on every variant needs at least 256 values, or eight fixed-length bits.
This remains true if the decoder knows the common visible history.
Given the reference family, the eight sign choices suffice for this
particular set of variants.

## Why all eight must contribute

Winding forces a visible zero. Start from the nearer endpoint, where
all the hidden amplitudes vanish, and go 9/16 of the way towards that
zero. Each hidden magnitude is at most 9/32. The visible magnitude
is at most 21/32 because it has at most 7/32 of a time unit left
to reach zero. For any chosen coordinate the other seven together
with the visible signal can account for at most

    7(9/32)² + (21/32)² = 63/64

of the conserved squared amplitude. The chosen coordinate must supply
the remaining 1/64. This argument works for every coordinate at once.

## Interpretation

This is a limit on inference in a class of models. It counts signed
states in a fixed coordinate convention. If sign is an arbitrary choice
of axes, these variants may describe the same physical state. Distinct
physical memories would require an independent reference or a later
interaction sensitive to sign. The proof does not show that one fixed
dynamical law can write every variant.

Run `atlas/check-phase-signs.sh` for [PhaseSigns.lean](PhaseSigns.lean).
