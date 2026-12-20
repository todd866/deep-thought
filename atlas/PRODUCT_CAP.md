# A sharp threshold for the strength of interactions

For 1,000 independent questions at margin one, the minimum number of
normal directions depends on the largest squared correction allowed
for any one question on any one word.

| Per-entry cap | Product interactions | Unrestricted interactions |
|---|---:|---:|
| 1.99 | 1,000 | 1,000 |
| 2 | 501 | 1 |

In the [quadratic graph model](CURVATURE_TABLE.md), the score is
uᵢ · vₓ − ‖hᵢₓ‖². A yes requires at least γ and a no at most −γ,
for all binary words x. Product interactions have hᵢₓₖ = aᵢₖ bₓₖ.
Unrestricted interactions can choose the mixed vector for each pair.

For n ≥ 1, γ > 0 and a nonnegative cap B on ‖hᵢₓ‖², both minima
equal n when B < 2γ. At B ≥ 2γ the product minimum is ⌊n/2⌋+1,
and the unrestricted minimum is one. This cap differs from the
[sum over a word](NORMAL_BUDGET.md) and the [weighted cost](WEIGHTED_ROW.md).
It imposes no total cost bound.

## Why the threshold occurs

Below 2γ every yes has direct score at least γ and every no has
direct score strictly below γ. Subtracting the direct vector for the
opposite word recovers all signs by linear readout. Hence n independent
directions are necessary. Dedicated axes suffice without corrections.

At 2γ a single direct score of γ can serve either answer. A correction
of zero preserves yes and a correction of 2γ gives no. In the product
model, d directions can supply d−1 dedicated axes and a common baseline
for up to d further questions. Each shared question selects a distinct
component of the state factor. This achieves 2d−1 questions, matching
the [linear feature bound](CORRECTION_FEATURES.md).

## How many questions must use the full allowance?

When B = 2γ and d < n, at least n−d+1 distinct questions must reach
the cap on some no answer. This holds even with unrestricted interactions.
The words witnessing the peaks may differ.

Take the questions that never reach the cap on a no. Add one question
that does. These vectors are independent. In any dependence, some
coefficient on a never-saturating question must be nonzero because the
added vector has positive projection on the all-yes word. Choose a
word by coefficient sign and subtract its opposite. Every weighted
difference is nonnegative and at least one is positive, contradicting
the dependence. Thus at most d−1 questions avoid the cap.

In the 501-direction construction exactly 500 questions hit the cap.
A system that must tolerate a uniform reduction below the cutoff while
preserving the same margins needs all 1,000 directions. The discontinuity
concerns exact feasibility under these assumptions. It supplies no
evidence for a physical phase transition.

[Lean proofs](ProductCap.lean) · [Exact arithmetic tests](test_product_cap.py)

Run `sh atlas/check-product-cap.sh` and `sh atlas/check-tests.sh -p test_product_cap.py`.
