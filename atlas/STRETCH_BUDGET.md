# What the critical shrinking radius can still tell us

Assume smooth unforced incompressible Navier–Stokes on ℝ³ with finite energy and a first singular time T, with enough regularity and decay for the enstrophy identity. This is a necessary condition under that hypothesis. No novelty claim is made.

## Keep the sign at the endpoint

Use the smooth split in the highdimensional note NS_PHASE_READOUT.md. Set τ = T−t, R = A τ^(2/5) with A positive and dimensional, Y = ‖ω‖₂² and L = log((T−t₀)/τ). Write

    N(t) = (∫ ω·S_near ω dx − ν‖∇ω‖₂²)/Y
    F(t) = (∫ ω·S_far ω dx)/Y.

Here near means pair separations at most 2R around each evaluation point. It does not select one spatial centre. Moving the curl to the smoothly truncated strain kernel costs an L² kernel norm bounded by C R^(−5/2), including the transition annulus. Consequently |F(t)| ≤ b/τ with b = C‖u(0)‖₂ A^(−5/2). Integrating from t₀ to t bounds the signed far integral by bL. At this radius the majorant is not integrable up to T.

[Leray’s lower rate, equation (1.2)](https://archive.intlpress.com/site/pub/files/_fulltext/journals/cms/2020/0018/0008/CMS-2020-0018-0008-a008.pdf) gives ‖∇u‖₂ ≥ c₀ τ^(−1/4). Incompressibility gives Y = ‖∇u‖₂². Thus E = Y(t)/Y(t₀) ≥ c exp(L/2) for some fixed c > 0. Integrating the enstrophy identity gives log E = 2∫(N+F). Hence

    ∫ₜ₀ᵗ N(s) ds ≥ (1/4 − b)L + (log c)/2.

In particular choose A large enough that b ≤ 1/8. The signed near term after subtracting all viscous dissipation must accumulate at least L/8 up to an additive constant. Equivalently, in log time its integrand is τN. This conclusion tolerates intermittent negative contributions. It does not require positive stretching at every instant. The 1/4 coefficient comes from squaring the gradient rate and then halving the log enstrophy balance.

## A test for proposed reorganisation

A sufficient way to contradict blow-up would be to prove ∫N ≤ aL+d with a+b < 1/4 uniformly as t approaches T for the chosen split. This permits some net amplification. Averages conditional on intense vortices, or the existence of a single coherent structure, cannot by themselves supply the bound. An exterior contribution can change the directions that enter N.

[Buaria and Pumir](https://arxiv.org/abs/2106.14370) report periodic numerical statistics. [Constantin and Fefferman](https://iumj.s3-us-west-2.amazonaws.com/abstracts/42034_abs.pdf) impose geometric conditions. Neither is taken here as a bound on N. For an empirical diagnostic, retain signed instantaneous stretching and dissipation, vary A, and compare their integral slopes over successively shorter physical intervals of equal log duration. Finite data cannot certify an asymptotic bound.

[Lean](StretchBudget.lean) verifies the scalar comparison, eventual exceedance and incompatible-slope cutoff assuming the integrated balance, exterior bound and lower rate. The spatial estimates, integration, rate theorem and existence of an appropriate upper bound are outside this formalisation.

## A stronger threshold at arbitrarily late times

Here s = L, P(s) and Q(s) denote the cumulative integrals of N and F in physical time, and S = P+Q = (log E)/2. A first singularity requires S(s) ≥ s/4−C. Keep the same smooth split in both exterior estimates. The energy bound gives Q(s) ≤ b s. Cauchy–Schwarz on the exterior strain kernel itself gives

    |Q′(s)| ≤ τ C₁ R^(−3/2) √Y(t)
            = D exp(S(s) − 2s/5),

where D = C₁ A^(−3/2) τ₀^(2/5) √Y(t₀). The factor τ converts physical time to log time. Choose the fixed multiplier A so b ≤ 3/20.

Suppose P(s) ≤ a s+d for some a < 1/4. Then γ = 2/5−a−b > 0 and Q′(s) ≤ D exp(d) exp(−γ s). Integration bounds Q above by Q(0)+D exp(d)/γ. This contradicts S(s) ≥ s/4−C for large s. An eventual slope bound can be extended to earlier times by raising d because P is continuous on compact intervals.

Consequently limsup P(s)/s ≥ 1/4. In particular, **every strict upper slope below 1/4 for the signed cumulative near term would exclude blow-up** at this split. The earlier lower bound on the liminf remains 1/4−b. The tradeoff is a stronger threshold with a weaker time quantifier.

[Lean comparison](FarBootstrap.lean) checks the derivative comparison by an exponential primitive, the contradiction and arbitrarily late exceedance, assuming the two scalar exterior bounds and Leray growth. It asks for an initial-segment bound explicitly. It does not derive those inputs from Navier–Stokes.

### Why limsup matters

Here is a scalar counterexample to replacing limsup by liminf. Fix 0 < b ≤ 3/20 and D = b. Outside unit intervals centred at s = 2^k for k ≥ 3 let S(s) = 2s/5 and Q′(s) = b. In each interval smoothly lower S to s/4 at its centre, keeping s/4 ≤ S ≤ 2s/5. Set Q′ to zero wherever S is lowered, tapering Q′ smoothly from b to zero before the dip and back afterwards within that interval. Take Q(0) = 0, P = S−Q. Both scalar exterior bounds hold. At most O(log s) total interval length has been used by time s, so Q(s)/s tends to b. The dip centres give liminf P(s)/s = 1/4−b. These functions need not arise from a fluid.

The physical test is therefore a bound on cumulative signed growth across all sufficiently late scales. A sequence of favourable windows alone cannot certify regularity.

## A directional quantity to measure

Use the same radius with b ≤ 3/20. Let ξ(x) denote unit vorticity, set to zero at zeros. For a pair x,y put r = |x−y|, e = (x−y)/r and

    h(x,y) = |(ξ(x)·e) [e·(ξ(x) × ξ(y))]| / √r.

This keeps the line of separation as well as the angle between vortices. Orthogonal vorticities can still give zero coupling if the separation is perpendicular to the first. Since the two factors are projections onto orthogonal axes, h ≤ |ξ(x) × ξ(y)|/(2√r).

At each x take the positive measure

    dμ_x(y) = (1−χ(r/R)) |ω(y)| r^(−5/2) dy,

with the smooth cutoff between zero and one. Write I(x) for its mass and H(x) for the mean of h under μ_x, setting H = 0 if I = 0. Define

    W(t) = ∫ |ω(x)|² H(x)² dx.

The mean can tolerate large angular outliers on sets of small **weighted** mass. Small volume alone is insufficient. The square of the mean is no larger than the mean square. This construction discards cancellation between pairs of opposite sign, so a large W need not indicate actual amplification.

### From geometry to the slope test

In the Biot–Savart derivative the term differentiating the numerator is skew and vanishes on contraction with ξ twice. The remaining term has absolute angular factor √r h and kernel coefficient 3/(4πr³). Thus the near production p satisfies

    p ≤ (3/4π) ∫ |ω|² H I dx
      ≤ (3/4π) √W ‖ω‖₆ ‖I‖₃
      ≤ C √(W Z Y),      Z = ‖∇ω‖₂²,  Y = ‖ω‖₂².

The last step uses homogeneous Sobolev and the order-1/2 Hardy–Littlewood–Sobolev bound from L² to L³, since I is dominated by the full positive potential. Here C includes both operator constants and 3/(4π). Completing the square yields

    (p − ν Z)/Y ≤ C² W/(4ν).

Therefore a first singularity would require

    limsup as t ↑ T of [∫ₜ₀ᵗ W(u) du] / log((T−t₀)/(T−t)) ≥ ν/C².

At a putative blow-up, an eventual strictly smaller upper slope would contradict the preceding result. Use physical time for the numerator. Equivalently, integrate τ W in log time. No numerical threshold is asserted without fixing constants. No bound on W from the evolution has been derived.

[Lean](AngleBudget.lean) checks the optimized absorption, cumulative comparison under differentiability assumptions, and contradiction with the two exterior estimates. The kernel identity, analytic inequalities and passage from an eventual slope to a global affine bound remain on paper. This belongs to the existing [hybrid geometric and analytic regularity programme of Grujić and Guberović](https://doi.org/10.1007/s00220-010-1000-4). No novelty or equivalence to their precise criterion is claimed.

[Discrete geometry controls](test_angle_budget.py) hold x-direction (1,0,0) and neighbour direction (0,1,0) fixed at unit separation. A line along the x-axis gives zero. Tilting it halfway toward the z-axis gives 1/2. Splitting the weight equally between opposite tilts gives signed mean zero but mean absolute factor 1/2. These are kernel tests, not simulated solutions.

## Count both directions before taking absolute values

This refinement concerns spatially integrated production. It would be invalid for stretching at one fixed observation point. Use the same radial cutoff on both directions and a symmetric inner truncation before exchanging x and y. Write u = ω(x), v = ω(y) for this section only, with e = (x−y)/r, and put

    a = e·u,   b = e·v,   c = e·(u × v).

Up to a common kernel coefficient and sign, the ordered contributions are ac and −bc. Under exchange, both e and the cross product change sign, leaving c unchanged. Their sum is (a−b)c. Define

    θ = |a−b|/(|a|+|b|),   with θ = 0 when both vanish.

Then |(a−b)c| = θ (|ac| + |bc|). The factor θ lies in [0,1] and is invariant under exchange. Averaging the integral with its exchanged copy, taking absolute values of the paired terms and swapping back in the second half gives the previous production bound with h replaced by θh. The two halves cancel the factor 1/2. This is an identity for the paired absolute envelope, not an assertion that the two local strains vanish. Pass to the limit from symmetric truncations using the nonnegative envelope when finite.

Define H_pair as the mean of θh under the same normalized μ_x and W_pair as the integral of |ω|² H_pair². Then W_pair ≤ W and the same necessary limsup threshold ν/C² applies to W_pair. The gain occurs before squaring the mean. Further cancellations between different pairs are still discarded.

For example, take e = (1,0,0), u = (1,1,0), v = (1,0,1). Then a = b = c = 1. Each ordered term has magnitude one but the combined term is zero. Reversing the first component of v gives b = −1, c = 1, θ = 1 and no gain.

### A second-order bound

Let m = |u| and d = |u−v|. For nonzero vectors, θ|a| ≤ |a−b| ≤ d and m |ξ(x) × ξ(y)| ≤ d by projecting u perpendicular to v. Consequently

    θ h ≤ (d/m)² / √r.

Pairs with v = 0 have zero measure weight. Points with m = 0 contribute zero to W_pair. A sufficient, deliberately strong example is d/m ≤ K r^(1/4) on contributing pairs with K bounded in time. Then W_pair ≤ K⁴ Y, integrable by the energy inequality. This condition controls relative magnitude as well as direction and may fail badly near zeros. It does not replace a half-order direction criterion with a quarter-order direction criterion.

[Lean](PairDepletion.lean) verifies the scalar identity, bounds, finite sum estimate and quadratic step given the two scalar projection bounds. The vector projections, exchange of integrals and continuum conclusion are paper arguments. The calculations do not establish that Navier–Stokes enforces this geometry.

[Discrete tests](test_pair_depletion.py) check both ordered contributions and strict improvement on 27 samples of the divergence-free field (sin y, sin z, sin x). They test the kernel algebra only.

## Compare the pair term directly with viscosity

At a fixed time write ℓ = 2R for the support radius of the smooth near **strain** cutoff. Retain p for integrated near production, Y for enstrophy and Z for the squared L² norm of the vorticity gradient G. Assume the smoothness and decay needed for the spatial integrations below. These estimates apply to the whole-space integral.

For h = re and δ = ω(x+h)−ω(x), the paired identity gives

    |p| ≤ 3/(8π) ∫ dx ∫_{r<ℓ} dh r⁻³ |ω(x) × e| |e·δ| |δ − e(e·δ)|.

We have enlarged the nonnegative cutoff to the indicator of its support. Apply Cauchy–Schwarz to the two increment factors using the remaining common weight. For each square, integrate G along the segment from x to x+h and apply Jensen. For example |e·δ|² ≤ r² ∫₀¹ |e·G(x+t h)e|² dt.

Write ⟨·⟩ for uniform spherical average over e and set

    A(z,e) = |e·G(z)e|²,     B(z,e) = |G(z)e|² − A(z,e),
    J(z,e) = 2 ∫₀^ℓ (ℓ−ρ) |ω(z−ρe) × e| dρ,
    X = ∫ ⟨J A⟩ dz,         V = ∫ ⟨J B⟩ dz.

Indeed, after translating z = x+t h, radial integration gives r dr dt. Substitution ρ = tr changes this to dr dρ over 0 ≤ ρ ≤ r ≤ ℓ. Integration in r yields ℓ−ρ. Each squared factor after Jensen is at most 2π times its corresponding moment X or V. Hence |p| ≤ (3/4)√(X V).

The spherical fourth moment gives ⟨A⟩ = ((tr G)² + |G|² + tr(G²))/15. Here |G| is the Frobenius norm. The trace vanishes by incompressibility of vorticity. Integration by parts gives ∫ tr(G²) = 0 since div ω = 0. Thus ∫⟨A⟩ = Z/15 and ∫⟨B⟩ = 4Z/15, the latter by ⟨|Ge|²⟩ = |G|²/3. The 1:4 ratio is global and unweighted. It need not hold at one point or after inserting J.

For Z > 0 define U = 15 X/(ℓ² Z) and W = 15 V/(4ℓ² Z) **in this section only**. These two averages of J/ℓ² weight distinct gradient components. Both are bounded by ‖ω‖∞. Put them equal to zero for Z = 0. We obtain

    |p| ≤ c Z,    c = ℓ² √(U W)/10 ≤ ℓ² ‖ω‖∞/10.

Keeping the two factors separate improves the simpler estimate ℓ² ‖ω‖∞ Z/8 from bounding their product by half the total squared increment. We do not claim an optimal constant. Even a large longitudinal moment cannot overwhelm viscosity through this bound if its transverse partner is small enough.

At the earlier critical split with b ≤ 3/20, a first singularity consequently requires

    limsup_{t ↑ T} ∫ₜ₀ᵗ [c(u)−ν]₊ Z(u)/Y(u) du / log((T−t₀)/(T−t)) ≥ 1/4.

This permits short failures of c ≤ ν, but the failures are weighted by Z/Y. The sharper diagnostic uses U and W separately. Replacing them by the global supremum loses the directional information. The remaining problem is to bound the accumulated excess from the evolution, which the spatial estimate alone cannot do.

[Lean](SegmentBudget.lean) checks the scalar inequalities and absorption given the moment bounds. [Exact quadrature tests](test_segment_budget.py) check spherical fourth moments, the split on transverse Fourier gradients and a counterexample to a pointwise 1:4 rule. The integral reduction and incompressibility argument are on paper. No simulated or measured flow was used.
