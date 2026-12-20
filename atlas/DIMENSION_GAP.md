# How expensive is a missing direction?

Take the [weighted model](CONTEXT_ENERGY.md) with n ≥ 4 questions. The
objective J charges squared context lengths plus w times the squared
mixed derivatives, summed over the n single-no words. All words must
meet margin γ > 0. The readout is linear and nonexpanding. Write J★ for
the optimum with no dimension limit. Assume w ≥ 0 and 0 ≤ δ ≤ 2γ.

Put L = min(δ, γ+w/2). Every model with d normal directions satisfies

    J − J★ ≥ (n−d)L².

When δ ≥ γ+w/2 and 1 ≤ d < n, a construction achieves

    J − J★ = (n−d+1)L².

Thus the gap between the lower bound and the constructed cost is L²,
independent of n. In this regime dividing by nL² gives the missing
fraction of directions to within 1/n. The upper construction need
not be optimal. With d = n the previous optimum is attained exactly.

## Concrete scale

At γ = w = 1, δ = 2 and n = 1000, J★ = 999750 and L² = 2.25.
An excess allowance of 225 requires [exactly 901 directions](STRICT_BUDGET.md).
The strict lower bound excludes 900. This differs from
the [810 to 880 comparison](SHARED_FRAME.md), which charges only mixed
derivatives and asks for 90% of a specific saving.

At this same scale a single direction has a witness costing 1002000,
only about 0.225% above optimum. A small relative error on the full cost
can hide almost every dimension because the baseline grows quadratically
and the excess grows linearly.

## Proof

The ideal direct score matrix is γ11ᵀ − LI. On a unit vector x its
squared output length is L² + (nγ²−2γL)(Σxᵢ)², at least L² since
n ≥ 4 and L ≤ 2γ. At least n−d orthogonal directions are annihilated by
the map that forms linear combinations of question vectors. On each,
the score error equals the ideal output up to sign. Bessel's inequality
adds the penalties without double counting. The weighted stability
bound converts squared score error to excess objective.

For the upper bound, dedicate d−1 axes and give the remaining k = n−d+1
questions one shared axis. Each shared question uses weight 1/√k and the
context uses coordinate γ√k. This preserves squared length on that axis.
On a shared no, the mixed correction absorbs the entire margin gap.
Each such context adds L² in the stated regime.

[Lean proofs](DimensionGap.lean) · Run `sh atlas/check-dimension-gap.sh`.
The [exact tests](test_rank_gap.py) check 216 cases with a weighted
coordinate for the shared axis to avoid numerical square roots.
