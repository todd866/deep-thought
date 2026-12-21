# What exact calibration buys

Let U be a fixed orthogonal update on a real space of dimension at most N, with N positive. Start with a unit vector x. The lag-zero reading is exactly one. Compare the next N overlaps with a^k, where 0 ≤ a < 1, using maximum absolute error.

## An exact threshold for silence

For a target of zero at every positive lag, a compatible system exists **if and only if the error allowance is at least 1/N**. At N = 100, readings within 0.01 of zero are possible. Any strictly smaller uniform tolerance forces at least 101 dimensions. The [unconstrained initial reading](DECAY_THRESHOLD.md) gives a threshold of 1/101 instead.

## Geometric decay

Write C = 1 + N(1+a)/(1−a). The smallest achievable uniform error is bounded below by (N+1)/(NC) and above by (1−a)/N. The lower bound improves on the previous 1/C by the factor (N+1)/N.

For a = 1/20 and N = 100, the lower bound is 1919/211900 ≈ 0.00905616. The upper bound is 0.0095. The [scalar root derivation](DECAY_RESOLVENT.md) narrows this gap to 10⁻¹⁵ using a paper argument and integer certificate. For instance, an error budget of 0.009 permits 100 dimensions when the initial reading is uncertain, while exact calibration requires at least 101. The exact 101-dimensional orbit supplies the matching calibrated example.

## Proof idea

Any N + 1 observed states in at most N dimensions satisfy a nontrivial linear dependence. Apply its coefficients to an ideal orbit. To bound the resulting vector from below, construct a second vector whose inner products with the ideal states equal the coefficient signs. Its squared norm is at most C. Cauchy–Schwarz then controls the squared sum of absolute coefficients.

Exact calibration makes every diagonal Gram error vanish. Only off-diagonal terms contribute to the upper estimate on the same vector. Combining the estimates gives the lower bound. For the upper bound rescale the previous construction to unit length. At a = 0 these arguments meet.

These are deterministic overlap bounds under one fixed isometry. Instrument readings, normalisation errors and changes in the update law need separate treatment.

[Lean source](CalibratedDecay.lean) includes the general bounds, exact silence criterion and numerical lower bound. Run `atlas/check-calibrated-decay.sh` for all seven checks and the axiom audit.
