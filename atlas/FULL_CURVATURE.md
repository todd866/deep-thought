# Charging for the whole quadratic graph

For n binary questions and all N = 2ⁿ contexts, the least possible squared
Hessian norm of the [curvature table](CURVATURE_TABLE.md) is

    2 γ n √N.

Exactly n normal directions suffice. Every realisation with fewer costs
strictly more. Padding by zero directions leaves the optimum unchanged.
The curvature margin γ is positive. At n = 20 and γ = 1 the optimum is
40,960. With one normal direction the mixed terms alone cost at least
41,942,960, over 1,023 times the optimum.

## The quantity being minimised

In the orthonormal tangent frame at the origin the graph's second fundamental
form has pure entries uᵢ for questions and vₓ for contexts. The mixed entries
hᵢₓ occur in both symmetric positions. Other off-diagonal entries are zero.
Thus its squared Frobenius norm is

    F = Σᵢ ‖uᵢ‖² + Σₓ ‖vₓ‖² + 2H,    H = Σᵢₓ ‖hᵢₓ‖².

Allowing extra question-question or context-context entries only increases
this norm for the same designated plane curvatures. In contrast with the
[peak mixed budget](NORMAL_BUDGET.md), this sum charges for every pure
coefficient and every context. It is a local geometric norm. It does not
price the tangent axes, physical energy, computation or storage. The total
tangent dimension remains n + 2ⁿ even in the one-normal construction.

## The lower bound

Write sᵢₓ = ±1 for the requested sign and Aₓ = Σᵢ sᵢₓ uᵢ. Every column
must satisfy nγ ≤ ⟨Aₓ,vₓ⟩ + Σᵢ ‖hᵢₓ‖² by the signed Gauss inequalities.
As x ranges over all words, each pair of distinct signs cancels in the sum.
Hence Σₓ ‖Aₓ‖² = N Σᵢ ‖uᵢ‖².

Expand Σₓ ‖Aₓ − √N vₓ‖² ≥ 0. Substitution gives the stronger estimate

    F ≥ 2 γ n √N + 2(1 − 1/√N) H.

The [normal budget theorem](NORMAL_BUDGET.md) forces a positive H when
d < n. The [one-normal sum](CURVATURE_COST.md) gives H ≥ γ n (N−2) at d=1.
For d=n, choose t² = γ√N, uᵢ = t eᵢ, vₓ = (t/√N) sₓ and h=0. This gives
curvatures ±γ and exactly balances the two pure contributions to F.

The saving comes from sharing the same question directions across all
contexts. The comparison requires all 2ⁿ answer patterns. Restricted
families need a separate analysis because their signs need not cancel.

[Lean](FullCurvature.lean) verifies the finite sums, inequality, strict
gap, attaining construction and numerical comparison starting with the
scalar Gauss expression. The interpretation as a graph Hessian remains
on paper. Run `sh atlas/check-full-curvature.sh` and
`sh atlas/check-tests.sh -p 'test_full_curvature.py'`.
