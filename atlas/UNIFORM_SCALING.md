# A vanishing advantage can still require many directions

Fix a target fraction ρ between zero and one. In the [simplex model](SIMPLEX_COST.md)
let D(n,ρ,γ,δ) be the least number of normal directions that brings the
total mixed cost down to at most n(2γ − ρδ). The available reduction from
the collapsed witness is nδ. Question vectors define a nonexpanding linear
readout, and the n single-no contexts have diameter at most √2 δ.
All binary words must meet the curvature margin γ.

[UniformScaling.limitRatio](UniformScaling.lean) proves

    D(n,ρ,γₙ,δₙ) / n → ρ²   whenever 0 < δₙ ≤ 2γₙ.

The margin and allowed separation may vary with n. For a given target
fraction and error tolerance, one size threshold works for all admissible
positive choices. This strengthens the [sharp coefficient result](SCALING.md)
from arbitrarily large examples to a limit across all sizes.

## Why zero is different

Set γ = 1 and ρ = 0.9. Even δₙ = 1/n² for n ≥ 1 gives an 81% limiting
dimension fraction, although the requested total improvement is only 0.9/n.
At δ = 0 the minimum is exactly one for every positive n, and the limiting
fraction is zero. The proofs are `atZero` and `zeroLimit`.

The distinction relies on a relative target with exact real arithmetic.
At zero the improvement requested is zero. With a fixed positive absolute
cost tolerance, the one-direction construction eventually suffices in the
1/n² example. The theorem makes no claim about a physical phase transition.

## How the gaps between sizes close

Choose a block with B rows and D columns that achieves the target after
adding one common offset direction. For any η > 0, `Scaling.stock` gives
a block with D+1 < (ρ²+η)B when ρ < 1. Repeat it on disjoint coordinate
sets k = floor(n/B)+1 times, then keep only n rows. Dropping output
coordinates cannot increase distances. The retained rows preserve their
norms and the interference bound. Add one common offset for the entire
readout after trimming. This costs kD+1 directions. The unused part is
bounded by one block, so its contribution to the ratio tends to zero.

The lower bound D(n,ρ,γ,δ) > (n−1)ρ² comes from the pair inequalities.
At ρ = 1 the original n-direction witness supplies the upper bound.
These statements concern mixed derivatives alone. The common offset and
the full Hessian are outside this cost.

Run `sh atlas/check-uniform-scaling.sh` and `sh atlas/check-scaling.sh`
for the Lean checks. The [rational tests](test_uniform_scaling.py) cover
the geometry of repeat and trim for sizes 1 through 19.
