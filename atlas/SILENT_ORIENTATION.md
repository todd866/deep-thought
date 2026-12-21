# One orientation bit fixes the entire scalar future

Assume a real space of dimension N + 1, a unit starting vector x and an unknown orthogonal update U. The first N + 1 scalar overlaps are ⟨x,Uᵏx⟩ = aᵏ for k from 0 to N, with |a| < 1.

The sign of det U resolves the [first echo](SILENT_ECHO.md) and determines every subsequent overlap. For N ≥ 1 both signs occur for the same vector history. The two next scalar readings differ by 2(1 − a²).

## What the observer knows

With the actual vectors through step N, the update is known on the first N orbit vectors. They span a hyperplane. Two distinct orthogonal completions must differ by a reflection, which reverses orientation. The sign therefore fixes the entire linear map.

With only scalar overlaps, orthogonality fixes all pairwise inner products in the recorded segment. A sequence of reflections aligns two compatible segments. If the updates have the same orientation, the aligning isometry intertwines them everywhere. The coordinates can differ while all future overlaps agree.

## Why the sampling assumption matters

Suppose each full update is two applications of the same orthogonal half-step W. Its determinant is (det W)² > 0. Thus all compatible models admitting such a half-step have the same scalar future. No continuity hypothesis is required. This applies to uniform sampling of an autonomous one-parameter orthogonal group. Merely specifying two different substeps would not imply the same conclusion.

This is a uniqueness result conditional on exact data and minimum dimension. It supplies no noise guarantee, no general inference about nonlinear dynamics and no proof that an arbitrary measured system admits a half-step. For a physical interpretation the status of that assumption matters as much as the observation record.

[Lean source](SilentOrientation.lean) covers vector rigidity, alignment, conjugacy, all future readings, the half-step constraint and the opposite-orientation alternative. Run `atlas/check-silent-orientation.sh` for all 11 theorem checks and the axiom audit.
