# How steep must a collective timing response be?

Use radians, the flat Euclidean torus metric and normalised Haar average E.
Let S be the product of n cosine signs and let ρ be a probability density.
The parity contrast is c = E[ρ S]. Keep the [one-block](PARITY_LEDGER.md)
interpretation when every proper marginal is uniform. No independence of
successive observations along a trajectory is implied.

## Exact slope envelope for these readers

Write a = π/2. Under |ρ−1| ≤ B < 1 and Lipschitz constant at most L, the
largest possible |c| is zero for L = 0 and otherwise

    F(n,L,B) = aL/(n+1) [1 − max(0,1−B/(aL))^(n+1)].

The same supremum holds for smooth even densities with uniform proper
marginals. The upper bound itself needs neither symmetry nor those marginals.

Let D be the distance to the nearest cosine zero in any coordinate. Reflect
that coordinate through its nearest zero. This volume-preserving involution
preserves D, flips S and moves the point by 2D. Ties form a null set.
Pairing the two integrands bounds |c| by E min(B,LD). Each coordinate
distance is independently uniform on [0,a] under Haar measure. Integrate
Pr(D > t) = (1−t/a)^n to obtain F.

Equality holds for ρ = 1 + S min(B,LD). Within a sign cell the distance
function is 1-Lipschitz. For opposite signs a shortest path crosses a zero
so its length is at least the sum of the two endpoint distances. The
density is even and its deviation flips under any single half-turn.
Integrating out any coordinate therefore leaves density one. Convolution
with a smooth even approximate identity preserves the two bounds and
symmetries, approaching equality uniformly in density.

For B = 0.9 the [blank-start threshold](PARITY_LEDGER.md) corresponds
to |c| ≈ 0.602879. Strictly exceeding it requires a slope above the root
of F = 1−2e*. Here e* is the blank-start crossover near 0.198561.
The roots for n = 3, 10 and 100 are about 2.1765, 6.8177 and 66.5645.
For L = λn, F tends to aλ[1−exp(−B/(aλ))]. This strictly increasing
limit gives a critical slope of approximately 0.663877 n asymptotically.
Increasing dimension at fixed L eventually loses the record advantage.

## A mean-square lower bound without a contrast cap

For n ≥ 2 and smooth ρ, even if the largest slope occurs on a tiny set,

    E ||∇ρ||² ≥ (n+1)(n+2) c² / (2a²).

Partition by the nearest coordinate. Fix all other angles and let b be
their smallest distance to a zero. In the selected coordinate the region
consists of intervals −b < t < b around each zero. Up to an overall sign,
the integral there is

    ∫ sign(t) ρ(t) dt = ∫ (b−|t|) ρ′(t) dt.

The endpoints vanish in integration by parts. Across all regions b−|t|
is the gap between the two smallest distances. Cauchy–Schwarz bounds c²
by the mean squared gap times E ||∇ρ||². The gap exceeds u with probability
n ∫₀^(a−u) (1−(x+u)/a)^(n−1) dx/a = (1−u/a)^n. Its second moment is
2a²/((n+1)(n+2)), proving the claim.

The [smooth product example](PHASE_PARITY.md) matches the order. Its
gate satisfies δ²(g′)² ≤ 1−g². With xᵢ = g(θᵢ)², the sum of
(1−xᵢ) times the product of all other xⱼ is at most one, as the probability
of exactly one failure in independent trials. Thus ||∇ρ|| ≤ 0.9/δ = 9n
everywhere while c ≥ 0.81. The quadratic order is necessary and sufficient.

For the time change θ̇ = ω/ρ, ρ is the dwell time per translation parameter.
These are bounds on spatial variation of that timing law. They do not
give dissipated energy or prove that a dynamical system evolves toward
the extremiser. They depend on the chosen metric and the cosine readout.

[Lean](PhaseParity.lean) checks pairwise bounds, attainment algebra,
opposite-cell control and the product recurrence. The integral and
smooth approximation proofs are analytic. [Tests](test_phase_budget.py)
check the formulas, reflections, threshold and smooth example numerically.

[Balanced reader extension](READER_MATCHING.md) proves the same sharp slope envelope over every balanced local binary readout.
