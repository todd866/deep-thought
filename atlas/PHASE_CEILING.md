# How much contrast fits in the smallest register?

Use [fresh private draws](PRIVATE_PHASE.md) and W = 2d+1 register
states, the minimum for positive contrast on every channel. Let α be
the common lower bound on fractions of ideal contrast, for every fixed
input history, averaging over update draws and the final test angle.

**Any horizon, any update order:** α ≤ 1/(2d).

**One round:** this ceiling is exact for scalar updates when
d = (3^H−1)/2, including 1, 4, 13 and 40. It is exact for every d
when the entire angle vector arrives at once. For general scalar
updates we obtain at least 1/(3^H−1), where H = ceil(log₃(2d+1)).
For d = 1 the [area proof](PHASE_AREA.md) gives the exact multi-round
optimum. The general multi-channel case remains open here.

## The decoder simplex

In n = 2d real dimensions let B be the Cartesian product of d closed
unit disks. The terminal decoder vector vₛ stacks d coefficient pairs
as in the [minimum-width proof](PRIVATE_PHASE.md). Each belongs to B
by the absolute cosine integral. Let K be their convex hull.

For each linear functional a choose a history whose final phase in
each nonzero pair points along aⱼ. The mean decoder vector lies in K
and has dot product with a at least α Σⱼ ‖aⱼ‖. This is the support
function of αB. Thus αB ⊆ K by finite-dimensional separation.

For α > 0, K has full dimension and only n+1 available vertices,
so it is a simplex. Let λᵢ be its affine barycentric coordinates and
cᵢ = λᵢ(0). Since −αvᵢ belongs to αB, we have

    0 ≤ λᵢ(−αvᵢ) = (1+α)cᵢ − α.

Equivalently write λᵢ = cᵢ + Lᵢ with linear Lᵢ. Testing the support
bound just in direction −Lᵢ produces a reachable mixture with mean
Lᵢ at most −αLᵢ(vᵢ), since vᵢ belongs to B. Nonnegativity of λᵢ
on this mixture suffices for the same inequality.

Summing gives nα ≤ 1. At equality all cᵢ = 1/(n+1). In particular
every optimal decoder simplex has its centroid at zero. This argument
uses neither independent inputs nor a specified transition rule.

## Direct first write, one scalar at a time

Keep the [ternary tree](TREE_PHASE.md) and assign channels in order of
arrival to nodes in breadth-first order. Start at any fixed leaf.
Only in round one, when visiting v with input θ and the current leaf
inside its subtree, discard the old child label. Choose child j with

    (1 + 2ρ cos(θ − 2πj/3))/3,    ρ = 1/(3^(H−depth(v))−1).

Descend uniformly at each remaining split. Outside the subtree do
nothing. The root performs the first draw and overwrites the initial
leaf. Earlier ancestors retain their child labels. Each node is reached
with probability at least the product of ancestor factors (1−2ρ)/3,
since all ancestors have already been written and other branches are
disjoint. Conditional on reaching the node its mean feature becomes
ρ exp(iθ). Later first-round writes preserve it.

The path product from the tree proof therefore gives contrast at
least 1/(3^H−1) in round one. The root attains that value exactly.
Use the original rotation updates in later rounds to guarantee
(3^H−1)^(−m) overall. This replaces the previous initialisation,
which unnecessarily attenuated a blank register. For four channels
and one round the guarantee improves from 1/32 to the optimum 1/8.

## Simultaneous input benchmark

Let N = 2d+1 and ω = exp(2πi/N). State s has channel features ω^(js)
for j = 1,…,d. Start at state zero. From state k and vector θ sample s
with probability

    Σⱼ [1 + cos(θⱼ + 2πj(k−s)/N)] / (d N).

All summands are nonnegative. Summing over s gives one by root
orthogonality. Multiplying by ω^(ℓs) before summing instead gives
ω^(ℓk) exp(iθℓ)/(2d). Only the difference frequency j = ℓ survives,
since 2 ≤ j+ℓ ≤ 2d < N. This gives (2d)^(−m) contrast and reaches
the ceiling for one round. The transition uses the full vector.
Its probability formula alone does not supply a scalar streaming
implementation at the same width.

[Lean](PhaseCeiling.lean) verifies the bound from these mixture inequalities and
direct projection identity. Separation, the simplex representation,
the tree dynamics and the Fourier sum are written arguments.
[Code](tree_phase.py) and [tests](test_tree_phase.py) check both
input models, including uneven trees and worst-direction branches.

As a negative control, reverse the first writes on the nine-leaf tree.
The root then resamples each chosen child's descendants uniformly,
so all three descendant means vanish. The order requirement is real.
Later rotation updates permit arbitrary order.

[Multiple rounds](SUFFIX_LOSS.md) force strict loss after the first
round and admit an exact law for one cyclic register.
