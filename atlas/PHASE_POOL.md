# Eight hidden coordinates, one shared waveform

Give each hidden real coordinate a speed limit of 1. Limit visible
complex speed to 3. Require a continuous family of unit-duration
paths from visible 1 to every requested phase z, conserving the sum
of visible and hidden squared amplitudes.

**Seven hidden coordinates are insufficient. Eight suffice, even when
all eight follow exactly the same waveform.** The count depends on the
specified caps. It is not a universal dimension of oscillatory systems.

## What the number measures

For any finite list of nonnegative coordinate speed limits kᵢ with
positive sum of squares, and a positive visible speed limit L, the
exact condition for feasibility is

    4/L² + 4/(∑ᵢ kᵢ²) ≤ 1.

The hidden vector's norm changes no faster than the Euclidean norm
of its velocity bounds. The [single-amplitude theorem](PHASE_FRONTIER.md)
then gives the necessary inequality. Conversely take a scalar solution
at that aggregate speed and distribute it along the fixed unit vector
k/‖k‖. Each coordinate stays within its own cap, and the hidden vector
stays on one line for the entire family of requests.

At L = 3 and unit caps the condition becomes n ≥ 36/5. The integer
threshold is 8. At fixed sum of squared caps, adding coordinates has
no effect on feasibility. One coordinate with speed limit √8 has
the same capacity in this task as eight with speed limit 1.

This separates the number of independently rate-limited carriers
from the number of independent patterns needed to run a solution.
The construction allows a shared drive. It does not derive spontaneous
synchronisation, a physical coupling law, or a thermodynamic saving.

## Verification

[PhasePool.lean](PhasePool.lean) proves the radial bound, necessity,
the explicit one-line construction, equivalence, budget invariance,
the equal-rate formula and the eight-coordinate threshold.
Run `atlas/check-phase-pool.sh` for the proof and axiom checks.
