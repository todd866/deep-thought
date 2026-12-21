# How precisely must a single pulse be timed?

The [oscillator writer](PHASE_PULSE.md) selects 128 programs with one duration.
Its guaranteed error radius is exactly 1/256 of the window. Every optimal
writer must use the same nominal durations, up to relabelling the programs.

## Assumptions and proof

A deterministic decoder sees only the perturbed duration. For each label i,
every error of magnitude strictly below rᵢ must keep that duration inside
(0,T) and return i. The open intervals around distinct centres cannot overlap.
Packing them into the window gives 2 ∑ rᵢ ≤ T. At equality, packing on each
side of each centre forces its position to be the sum of all preceding
interval widths plus its own radius.

For n bits and T = π, the maximum common radius is π/2^(n+1).
The cosine signs at rates 1, 2, …, 2^(n−1) attain it. All optimal centres
are odd multiples of that radius. Errors exactly at the radius are excluded.

The interval argument is elementary. Its role here is to separate the
precision supplied by a timing input from the internal dynamics that store
and use a program. It imposes no unique oscillator architecture and gives
no bound for a decoder with additional independent inputs.

[Lean proof](PulsePackingLimit.lean) · Run `atlas/check-pulse-packing-limit.sh`
from the repository root to check all eight theorems and their axioms.
