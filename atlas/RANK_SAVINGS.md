# How much dimension survives a tolerance for error?

In the [simplex model](SIMPLEX_COST.md), start with n questions and charge
the n contexts with one no each. All binary words must meet the margin γ > 0.
The direct linear readout cannot expand Euclidean distances. The charged
contexts have diameter at most √2 δ, where 0 < δ ≤ 2γ.

The one-direction collapsed witness costs 2γn. The best unrestricted cost
is 2γn − nδ. Let ρ be the fraction of that improvement we want to keep.
A model with total mixed cost at most 2γn − ρnδ must satisfy

    d > (n − 1)ρ².

Here d counts normal directions in the quadratic graph. For 0 ≤ ρ < 1,
allocating one direction to each of ⌈ρn⌉ questions and one shared direction
to the rest suffices whenever that leaves at least one shared question.
The unrestricted construction always suffices in n directions.

| Fraction of available savings | Necessary d at n = 1000 | Sufficient d |
| --- | ---: | ---: |
| 50% | 250 | 501 |
| 90% | 810 | [880](SHARED_FRAME.md) |
| 99% | 980 | 991 |
| 100% | 1000 | 1000 |

The 90% row uses the [Lean-verified shared construction](CollectiveBound.lean). The bounds leave a gap at this finite size. [Scaling](SCALING.md) proves that the lower coefficient is sharp across sizes. At γ = 1 and δ = 0.000001,
90% means reducing 2000 to 1999.9991 or less. The absolute improvement can
shrink to zero while the dimension bound at a fixed fraction stays unchanged.

## The proof

Write uᵢ for question directions and vᵢ for the single-no contexts. Testing
the readout on each coordinate axis bounds the sum of squared question
lengths by d. The all-yes context has strictly positive inner product with
every question direction, so the sum of question directions cannot vanish.
The squared pairwise distances among them therefore sum to strictly less
than 2nd over ordered pairs.

The two margin constraints on each disagreement bound the savings for
that pair by the inner product of uⱼ−uᵢ with vᵢ−vⱼ. Multiply by 2ρδ and
use the nonnegativity of the squared length of δ(uⱼ−uᵢ) − ρ(vᵢ−vⱼ).
Sum over ordered pairs and apply the diameter and question bounds.
Every charged context occurs 2(n−1) times. Cancellation gives the result.

For the upper bound, give m questions independent unit axes. The remaining
r = n−m questions all use weight 1/r on one common axis. Its context
coordinate stays at rγ. Each dedicated question lowers its direct score by δ
on a no. The mixed coefficients supply the remaining correction to −γ.
This saves exactly mδ and keeps the readout nonexpanding.

[Lean proofs](RankSavings.lean) include the general bounds and the 810
corollary. Run `sh atlas/check-rank-savings.sh` and
`sh atlas/check-tests.sh -p test_rank_sweep.py` for the axiom audit and
135 independent rational test cases. These costs are sums of squared
mixed derivatives. No conversion to physical energy is assumed.
