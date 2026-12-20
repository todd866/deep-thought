# Where the missing dimensions go

The [one-direction example](WEIGHTED_ROW.md) can answer 1,000 independent
binary questions. Its squared corrections necessarily span **1,000 linear
features** across the possible words. This conclusion needs no cost budget.

For n questions, the score on question i and word x is

    uᵢ · vₓ − Cᵢₓ,     Cᵢₓ = ‖hᵢₓ‖² ≥ 0.

Every word must be realised with positive margin γ. Allow d normal
directions for the direct term and ask for the smallest r with
Cᵢₓ = aᵢ · bₓ in r dimensions. The factors may have either sign.
For 1 ≤ d < n, the exact answer is

    r = n − d + 1.

This counts linear features of the squared correction table. It does
not measure the length of a program generating those features, the
number of physical carriers, or the dimension of spacetime. The upper
construction imposes no additional cost or separation constraint.

## Why the extra feature is necessary

Concatenate the direct and correction features. Each question now has
a linear readout on d+r coordinates. All 2ⁿ answer patterns occur,
so the n readouts are independent. At least one correction is nonzero,
since otherwise d directions alone would realise all n questions.

That correction defines another linear readout, nonnegative on every
word and positive somewhere. It cannot be a combination of the n answer
readouts. For any nonzero combination choose a word that gives each
nonzero coefficient the opposite sign. The combination is then negative.
This proves d+r ≥ n+1. For one separable product per mixed component,
r ≤ d, so 2d ≥ n+1 whenever d < n.

For equality, dedicate d−1 directions to questions with scores ±γ.
The last direction supplies a constant γ to every remaining question.
Each remaining question gets one feature subtracting 2γ on its no
answers and zero otherwise. The resulting scores are exactly ±γ.

## How much error can hide a feature?

The lower bound survives any entrywise nonnegative approximation to C
with absolute error strictly below γ everywhere. Replacing C by that
approximation preserves every sign, so the same proof applies. At
error γ the example with d = 1 permits the constant approximation γ.
It makes all approximate scores zero. This shows exactly why the strict
inequality is needed. It does not give a working one-feature classifier.

[Lean proof](CorrectionFeatures.lean) · [Rational rank tests](test_correction_features.py)

Run `sh atlas/check-correction-features.sh` and
`sh atlas/check-tests.sh -p test_correction_features.py`. Tests cover
28 choices of n and d, enumerating 3,076 word instances.
