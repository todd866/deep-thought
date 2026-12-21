# The exact error price of removing one dimension

For a real orthogonal update U and a starting vector x, compare the overlaps ⟨x,Uᵏx⟩ against aᵏ at every lag from 0 to N, where 0 ≤ a < 1. The error is the largest absolute discrepancy, including lag zero. The starting vector can vary in length.

The [exact trace](SILENT_DILATION.md) takes N + 1 dimensions. The minimum uniform error possible in N dimensions is

    ε* = 1 / (1 + N(1+a)/(1−a)).

Below ε* even N dimensions are insufficient. At ε* a fixed orthogonal map in exactly N dimensions works.

## The 100-step case

For a = 1/20 the threshold is 19/2119, approximately 0.00897. A tolerance of 0.0089 requires 101 dimensions. A tolerance of 0.009 admits 100. This budget is measured relative to the geometric target. The [clipped record](ROBUST_DECAY.md) has a different centre, so its exact tolerance threshold does not follow.

## Why the bound is attained

Filter the trajectory into its initial vector and subsequent residuals vᵢ − a vᵢ₋₁. For the exact model these vectors are orthogonal. The initial vector has squared length 1 and the residuals have squared length 1 − a². An error in the original overlaps gets multiplied by at most 1 + a for each filtered argument. Weighting the initial vector separately gives the lower bound by testing a putative linear dependence.

For the converse construct a direction b with alternating inner products ⟨vᵢ,b⟩ = (−1)ⁱ. Its squared norm is 1/ε*. Project every vᵢ onto the hyperplane perpendicular to b. The new lag-k overlap is

    aᵏ − (−1)ᵏ ε*.

Each reading pays the same absolute error. The resulting Gram matrix still depends only on lag, so a sequence of reflections constructs one orthogonal update for the entire projected trajectory.

**Calibration matters.** The constructed starting vector has squared norm 1 − ε*. If lag zero is calibrated exactly to one, the lower bound survives but this example no longer attains it. This is a deterministic uniform approximation theorem. It assumes neither independent errors nor a noise distribution.

[Lean source](DecayThreshold.lean) includes the general lower bound, matching construction and exact dimension equivalence. Run `atlas/check-decay-threshold.sh` for the 11 checks and axiom audit.
