# A ternary tree keeps more signal at minimum width

In the [private phase model](PRIVATE_PHASE.md), d channels need at
least 2d+1 states for a positive expected contrast on every fixed input.
At that exact width the following reader guarantees a fraction

    2 / (3^H − 1)^(m+1),     H = ceil(log₃(2d+1))

of ideal contrast on every channel after m rounds. For fixed m this
guarantee falls polynomially in d. For fixed d it still falls
exponentially in m. This is an achievable guarantee, not an upper
bound on the performance of other readers.

For four channels and one round, nine states now give 1/32, compared
with 1/36⁴ in the original simplex construction. The change is entirely
in the transition law and decoding geometry.

## One state, several phase coordinates

Split a shallowest leaf into three until there are d internal nodes,
one per channel. The register is one leaf of the resulting tree.
Every split adds two leaves. At height H every level before the last
internal level is full, so 3^(H−1) < 2d+1 ≤ 3^H.

For node v define fᵥ on leaves. Outside its subtree fᵥ is zero.
Inside child i it equals ω^i for i = 0,1,2 and ω = exp(2πi/3)
(where the i in the exponential is the imaginary unit). Decode a
nonzero feature with the sign of the cosine at its argument plus
the test angle. Use a constant sign at zero. Normalised contrast
is the real part of the mean feature times exp(−iUᵥ), with Uᵥ
the true accumulated angle.

## Updating one channel

At depth k write h = H−k, Bₕ = 3^h−1, ρ = 1/Bₕ and τ = (1−2ρ)/3.
On angle θ at v leave every outside leaf alone. From inside child i
assign child j probability

    Pᵢⱼ = [1 + 2ρ cos(θ + 2π(i−j)/3)] / 3.

Reserve mass τ from the diagonal for keeping the exact old leaf.
For each remaining mass choose its destination child, then descend
using independent uniform choices among three children until a leaf.
This descent is uniform at each split, which can give unequal leaf
probabilities. It can be implemented as one draw over next states.

The three weights sum to one and each is at least τ. Summing them
against the three roots gives ρ exp(iθ) ω^i. For any current leaf,
the conditional mean of each feature after this update is therefore

* ρ exp(iθ) times its old value for v,
* τ times its old value for every strict descendant,
* its old value for every ancestor or disjoint node.

For the descendant identity, every fresh descent has zero mean on
the descendant, since conditional on reaching it all three choices
are equally likely. Outside the updated subtree descendant features
are already zero. Ancestor features are constant on that subtree.

## Initialisation and repeated rounds

Initialise by descending from the root with local probabilities
(1+4ρ, 1−2ρ, 1−2ρ)/3. These give conditional mean 2ρ at the split.
Each channel is reached with probability at least the product of
ancestor τ values. Initialisation can be combined with the first
transition, without storing another index.

Since Bₕ = 3Bₕ₋₁ + 2, each ancestor contributes τ = Bₕ₋₁/Bₕ.
The product of those factors times the node's own ρ equals 1/B_H.
Thus the initial mean is real and at least 2/B_H. Each round multiplies
it by exp(iθᵥ)/B_H regardless of update order, proving the guarantee.
This commutation concerns the feature expectations. Individual random
trajectories need not agree.

[Lean](TreePhase.lean) checks the local rotation algebra, reserved
mass inequality and arbitrary-depth telescoping. The tree argument
and interpretation are analytic. [Tests](test_tree_phase.py) check
[transition rows](tree_phase.py) on balanced and partial trees and
propagate full distributions in both orders. The state measure omits
the cost of producing accurately biased draws and estimating small
means across repetitions.

[Direct first writes](PHASE_CEILING.md) improve the guarantee to
(3^H−1)^(−m) and reach the one-round ceiling for complete trees.
