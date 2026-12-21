# A dimension certificate from a quiet record

A sensor reports 101 numbers, starting at step zero.

    1, 0.05, then 99 zeros

Assume the true readings are overlaps of a starting vector with its successive images under one fixed real orthogonal map. Each report is accurate to within 0.006 in absolute value. The minimum compatible dimension is **exactly 101**.

The zeros are actual readings. A missing sample provides no such bound. No late signal needs to be resolved above the error floor. Instead the long run of small returns constrains how often the trajectory can reuse its earlier directions. Orthogonality turns each measured lag into constraints on many pairs of states.

## Error budget

If the total absolute discrepancy from a^k is at most ε at every lag from zero through N, a sufficient condition for dimension at least N + 1 is

    (N + 1)(1 + |a|)² ε < 1 − a².

The proof compares the residuals vᵢ − a vᵢ₋₁ with those of an exact orbit. Filtering both arguments of the inner product amplifies entrywise error by at most (1 + |a|)². The exact residuals are orthogonal with squared norms at least 1 − a². After normalisation, [ScalarReturn](ScalarReturn.lean) supplies a linear independence test.

For the displayed record use a = 1/20. The discrepancy from clipping the tail is at most 1/400 = 0.0025. Adding sensor error gives ε = 0.0085. The left side is 0.94649625 and the right side is 0.9975. The matching [exact orbit](SILENT_DILATION.md) fits the reported values within the instrument tolerance, proving feasibility in dimension 101.

The tolerance criterion is sufficient. No optimal noise threshold is claimed. The certificate depends on a fixed isometry and this specific overlap sensor. A constant output from an arbitrary sensor cannot establish a dimension bound. A uniform absolute error budget also differs from a statistical noise estimate. The exact echo and orientation conclusions have not been extended to noisy readings here.

[Lean source](RobustDecay.lean) proves the perturbation estimate, dimension certificate, separate instrument and model error bounds and matching clipped example. Run `atlas/check-robust-decay.sh` for the ten theorem checks and axiom audit.
