# Independent phase inputs force repeated volume loss

In the [private-draw experiment](PRIVATE_PHASE.md), take d channels,
m rounds, and the minimum N = 2d+1 states. Within each round each
angle arrives separately, in a fixed known order, with no extra memory
between scalar updates. For every fixed input history suppose each
channel guarantees fraction α > 0 of ideal contrast averaged over
fresh private randomness and its test angle. Then

    α ≤ 2^(−m) / √d.

Combine this with the [one-round and suffix bounds](SUFFIX_LOSS.md)
by taking the minimum. At d = 1 this recovers the [exact law](PHASE_AREA.md).
At d = 4, m = 4 the new upper bound is 1/32. The [direct tree](PHASE_CEILING.md)
achieves 1/4096 there, so the multi-channel optimum is still open.

## Why each scalar step costs volume

Represent the N decoder vectors in dimension n = 2d by rows of a
square matrix C with leading column one. Each pair of coordinates
lies in the unit disk. As in the [area argument](PHASE_AREA.md),
interpolate all scalar transition matrices on a fine periodic mesh.
Every history loses at most m times the mesh spacing in each channel,
by expanding the product into grid histories. Write β > 0 for the
remaining guarantee and pass to the limit at the end.

Work backwards while a whole first round remains free. Let y be the
last unfixed scalar angle, P(y) its continuous stochastic transition,
and R(y) the homogeneous matrix rotating just its channel, with sign
chosen so right multiplication by R(−y) subtracts the phase. Then

    C_y = P(y) C R(−y)

gives a valid decoder for the prefix, as does every convex combination
of the C_y. The prefix state distribution is independent of y. Testing
all directions of the d phase pairs in the first round shows the
decoder simplex contains β times the product of unit disks, by the
[support argument](PHASE_CEILING.md). Thus every mixture is nonsingular.

The loop C_y contracts linearly to C₀ through nonsingular matrices.
Consequently the loop P(y) = C_y R(y) C⁻¹ is homotopic in GL(N,ℝ)
to C₀ R(y) C⁻¹. Multiplication by fixed invertible matrices preserves
noncontractibility. A full turn in one coordinate plane is noncontractible
in GL(N,ℝ) for N ≥ 3. This uses the rotation generator in SO(N) and the
homotopy equivalence with the positive determinant component, as in
[Classifying Spinor Structures, pp. 86–88](https://arxiv.org/pdf/math-ph/0106007#page=86).

By the [stochastic matrix theorem](QUARTER_GATE.md) some y has
|det P(y)| ≤ 1/4. Fix that input, absorb the derotated decoder and
repeat. This selects one suffix independently of the private draws.
There are d(m−1) such steps. With simultaneous vector inputs this
argument only charges once per matrix, so the scalar count is essential.

## Endpoint bounds

Initially scale the n coordinate columns by √2. Each row then has
norm at most √N. Hadamard's inequality gives

    |det C_initial| ≤ N^(N/2) / 2^d.

After the chosen suffix let the columns of C_final inverse be
(cᵢ, ℓᵢ). They are barycentric coordinates evaluated by
x ↦ cᵢ + x·ℓᵢ. These are nonnegative on the Euclidean β ball contained
in the product of disks of radius β, so cᵢ ≥ β‖ℓᵢ‖ and Σ cᵢ = 1.
Scale the last n rows of the inverse by β√n. Column norms are now at
most √N cᵢ. Hadamard and arithmetic–geometric mean give

    (β√n)^n / |det C_final| ≤ N^(N/2) ∏ cᵢ ≤ N^(−N/2).

The ratio of final to initial determinant magnitudes is therefore at
least (2√d β)^(2d) and at most 4^(−d(m−1)). Taking roots and removing
the interpolation slack gives the stated bound.

[Lean](QuarterGate.lean) checks the last power implication. [QuarterRetract](QuarterRetract.lean)
verifies contraction of continuous loops inside the strict matrix region.
The phase-to-loop reduction, rotation obstruction and endpoint
estimates remain analytic. The result is about a
specified register model, with no thermodynamic interpretation assumed.
