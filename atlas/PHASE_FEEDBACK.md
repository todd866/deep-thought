# Feedback saves readings and spends precision

For n independent unit complex phases, [fixed real-linear measurements](PHASE_RANK.md)
need 2n real outputs. With exact feedback, n+1 suffice. This is a strict
saving for n ≥ 2. We do not claim optimality among adaptive protocols.

1. Read the n real parts xᵢ. The missing imaginary parts have known magnitudes
   rᵢ = √(1−xᵢ²). Only their signs remain unknown.
2. Let δ be the smallest positive rᵢ, using 1 if all are zero. Give each
   nonzero channel weight 2ⁱ δ/(2ⁿ rᵢ), indexed from zero. Ignore zero
   channels. Read one weighted sum of the imaginary parts.

The weights are nonnegative and sum to less than one. The final reading is
δ/2ⁿ times a sum of signed powers of two. The highest differing sign outweighs
all lower differences. Each stage is linear once its coefficients are set.
The second stage depends on the first, so the complete record is nonlinear.

## Where the saving goes

With the first stage exact, absolute error strictly below δ/2ⁿ on the last
reading guarantees unique recovery. When channel zero has nonzero imaginary
part, reflecting only that phase gives an ambiguous midpoint at equality.
If that channel is inactive the bound can be conservative.

For ten phases with δ = 1, this uses 11 readings instead of 20 and requires
last-stage error below 1/1024. One phase arbitrarily close to the real axis
can drive the tolerance arbitrarily low. At exactly zero its sign is already
settled. Detecting that boundary assumes exact first-stage data.

The result counts real outputs. It does not bound the number of digital bits,
physical preparation costs, or robustness to noise in the first stage.

[Lean](PhaseFeedback.lean) proves the separation, recovery, boundary example
and gain budget. Run `sh atlas/check-phase-feedback.sh` and
`python3 -B -m unittest atlas.test_phase_feedback`.
