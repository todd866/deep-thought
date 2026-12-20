# A hidden separation can happen exactly once

Choose any initial state encoded by the [binary shift](PHASE_PROBE.md)
and any set S of integer sample indices. A second initial state produces
the same visible point motion for all real times. The two internal states
separate on precisely the prescribed schedule. Both follow the same
reversible law with no interventions.

[PhaseBurst.lean](PhaseBurst.lean) compares the planar states in the maximum
norm every third driver step. Flip the original word exactly on S.
The present bit selects one of two disjoint amplitude intervals.
Neighbouring bits also affect the amplitude, but the recurrence limits
their combined effect.

| Sample index n | Internal distance |
| --- | --- |
| In S | At least 0.08 |
| Outside S | At most 0.01 |
| More than k samples from every member of S | At most 16^(−k) |

Thus a threshold of 0.045 recovers S even with arbitrary additive errors
of magnitude at most 0.03 in the **internal distance**. This requires
access to both internal states. The shared visible motion gives no such
access. The error bound concerns the readout alone, with exact dynamics
and potentially unbounded precision in the initial conditions.

For S consisting of a single index, the distance tends to zero towards
both the past and the future. It stays positive at every sample because
the driver is invertible. Even one isolated event can therefore separate
two histories that agree visibly forever and approach each other
internally in both directions.

Run `sh atlas/check-phase-burst.sh` for the Lean proofs. See
`arbitrarySchedule` for the joint quantifiers and `burst` for the
two-sided limit in epsilon form.
