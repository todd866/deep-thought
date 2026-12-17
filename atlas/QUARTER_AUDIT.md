# Does organised cancellation save work?

Take eight disjoint copies of u = curl[z φ(q)(−y,x,0)], q = |x|², with four unit balls and four half-radius balls on two quarter-turn orbits about the vertical axis. Scale space alone. Use φ(q) = (1−q)₊⁴. The single-ball angular reduction for stretching production P = ∫ω·(ω·∇)u gives

    P/π = −4/15 ∫₀¹ q^(5/2) (14φ′ + 4qφ″)² (φ + 6qφ′/7) dq
        = −512/105 ∫₀¹ s⁶(13s²−7)²(1−s²)⁷(7−31s²) ds
        = −1778384896/75293843625.

Here q = s². The result agrees with the independent Cartesian polynomial computation. For smooth data use a common smooth radial approximation inside the ball close enough in C² for the potential to preserve the strict sign. Write p = |P| for the chosen profile. Only the polynomial has the stated rational certificate.

## What the signs control

Each copy contributes ±p since three gradients cancel the volume scaling. Disjointness makes kinetic energy E = ∫|u|²/2, enstrophy Y = ∫|ω|² and Z = ∫|∇ω|² additive. Their respective scale factors are ρ³, ρ and 1/ρ, giving totals 9/2, 6 and 12 times the unit values. Even the initial kinetic energy density is independent of the signs.

Of 256 assignments, 70 have four positive contributions. Only four alternate around both rings. Thus 66 controls cancel without this prescribed symmetry. Additivity alone explains the cancellation. No communication between regions is required.

## Two experiments with different objectives

For smooth decaying unforced Navier–Stokes flow on ℝ³ with viscosity ν > 0, integration by parts gives E′ = −νY and Y′ = 2P_total − 2νZ. Thus E″ = 2ν²Z − 2νP_total. Comparing all-positive production with any balanced pattern,

    E_positive(t) − E_balanced(t) = −8νp t² + o(t²).

Now hold E fixed by adding the distributed force f = λu with λ = νY/(2E). The input power W = ∫f·u = νY exactly replaces dissipation. The extra term 2λY in Y′ initially agrees for all patterns. Hence

    W_positive(t) − W_balanced(t) = 16νp t + o(t).

The balanced flow saves work relative to positive production under this feedback. All-negative production saves just as much again relative to balance. Neither comparison selects symmetry. The controller assumes access to global enstrophy and does not charge for sensing or preparation. Equal kinetic energy need not give equal useful transport. Compare the four alternating patterns with the 66 controls at matched transport, including preparation and maintenance costs, to test for a sustained benefit.

## Moving rigid reversals

The Fourier velocity is proportional to k_z(−k_x k_z,−k_y k_z,k_x²+k_y²) times a common radial factor, by twice differentiating the radial transform and taking the curl. With a = k_z/|k|, angular averages of a⁴(1−a²) and a²(1−a²)² are 6/105 and 8/105. Plancherel gives vertical energy share 4/7, preserved by disjoint summation and vertical-axis rotations. Thus |2∫(|u|²−3u_z²)| = 20E/7 for every pattern. Under the [moving-frame assumptions](INVERSION_BUDGET.md), the alternating data in an enclosing ball of radius R satisfy

    liminf (t ↓ 0) m_rigid(t)/t ≥ 5√3 E/(14π R⁴).

Loss of rigid reversal leaves the evolution of total stretching open.

[Lean](QuarterAudit.lean) verifies the radial integral, alternating sum, scalar curvature ordering and conditional vertical-share algebra. [Tests](test_quarter_audit.py) check the sign enumeration, scaling and moments. The angular reduction, smoothing, PDE, feedback and moving-frame arguments are on paper. These comparisons establish neither a free-energy principle nor singularity suppression.

## Which balanced patterns separate first?

For sufficiently smooth decaying flows with the same feedback as above, write A = −Δ, N(u,v) = −(u·∇)v, B(u) = Leray N(u,u). Then u′ = B − νAu + λu, P = ⟨Au,B⟩, Z = ⟨Au,Au⟩ and

    Y″ = 2 DP[u′] − 4ν⟨Au,Au′⟩ + 2λ′Y + 2λY′.

Evaluate at the initial instant. On balanced data λ and λ′ are common and DP[λu] = 3λP = 0. Although B is nonlocal, it is identical for every sign choice because the initial supports are disjoint. In DP[B] = ⟨AB,B⟩ + ⟨Au,DB[B]⟩ the projection in the second pairing drops out against divergence-free Au. Each remaining local product contains two factors from the same signed copy, so this term too is common. The purely viscous quadratic pairing is also common.

The varying part is therefore −2ν times the sum of the local cubic coefficients

    C(u) = 3⟨Au,A N(u,u)⟩ + ⟨Au,N(Au,u)⟩.

Here ⟨Au,N(u,Au)⟩ vanishes by integration by parts. Each coefficient scales as ρ⁻² (five derivatives, three volume powers). For the negative-production polynomial template the two pairings divided by π are −436207616/500528875 and −6610223104/6506875375. Thus for its sign reverse C/π = 2147483648/591534125 > 0. These are initial spatial integrals only. To pass to smooth examples approximate the potential in W^{4,3} by radial cutoff smoothing of its scalar profile, shrinking support slightly first. The potential vanishes to fourth order at the boundary, so its weak fourth derivatives are bounded. All three-factor integrals converge by Hölder since each velocity factor has at most three derivatives. Both strict signs survive.

Let c > 0 be C for the smooth positive-production copy, and s the sum of the four production signs on half-radius balls. The unit balls have sign sum −s. Since W = νY, for a common K,

    W″(0) = K − 2ν²c(−s + 4s) = K − 6ν²c s.

All balanced assignments share W(0) and W′(0). Relative to an alternating pattern, cumulative input work through time t differs by −ν²c s t³ + o(t³). Of the 70, the counts for s = −4,−2,0,2,4 are 1,16,36,16,1. Thus 17 use less work at sufficiently short positive times and 17 use more. The four alternating and 32 other ring-balanced patterns are indistinguishable to this order. Those 32 are the appropriate controls for isolating spatial order from scale. Equal energy remains the only controlled output.

Lean checks the fraction combination, balanced simplification and strict ordering. The 256-word enumeration is executable. The differential identities and smoothing argument are analytic, with the two pairings independently computed in the highdimensional companion script check_quarter_curvature.py.

## Rotation delays the first possible spatial effect

The 36 ring-balanced assignments remain tied through **fourth order in cumulative work**. This uses exact quarter-turn equivariance of the equations and the two rings, including their pressure field. It requires smooth data and sufficiently many time derivatives at zero. It does not assume that the evolving field retains a reversing symmetry.

Write u_j for the jth time derivative at zero. Call a field local if it is supported in the initial balls and on ball i depends only on sign σ_i. Such dependence reduces to a constant plus a multiple of σ_i. A common field can extend everywhere. A global linear field can depend on all signs at every point. Here λ, λ′ and λ″ are common by the preceding calculation.

* u₀ is local and purely signed. u₁ is the common B plus a purely signed local field.
* u₂ contains common terms, purely signed local terms and a global linear term from DB[B]. Indeed the two signed factors in DB applied to the local part of u₁ cancel before projection. Crucially A u₂ is local plus common since A Leray = −Δ + grad div on ℝ³.
* In P″ every trilinear product has derivative indices (0,0,2) or (0,1,1), up to permutation. Use P = ⟨Au,N(u,u)⟩ to keep products local. In the first case two initial signs square away. In the second all signs at a point belong to one ball. Thus P″ is affine in the signs. So is Z″ by locality of A u₂.
* Consequently Y‴ is affine on this family by differentiating Y′ = 2P − 2νZ + 2λY. Every cyclic rotation gives the same scalar, and averaging the four rotations annihilates each sign separately. Thus Y‴ and λ‴ are common.

At the next order u₃ has degree at most two in the signs, since its new products pair u₀ with u₂ or u₁ with itself. In P‴ the index triples are (0,0,3), (0,1,2), (1,1,1). The first loses both initial signs, the second has at most one local sign times an affine field, and the third depends pointwise on at most one sign. Thus P‴ has degree at most two. In Z‴ the only potential cubic is ⟨Au₀,Au₃⟩. Applying A removes the outer projection, so each quadratic term of Au₃ on ball i has a factor σ_i from u₀ paired with the global linear part of u₂. Pairing again with Au₀ removes that factor. Hence Z‴ is affine. These arguments use locality of spatial derivatives, never locality of pressure.

### Four checks on the fifth-order work coefficient

Write F = νY⁽⁴⁾(0)/120, the coefficient of t⁵ in cumulative work. It is a rotation-invariant quadratic response on the balanced family. Set A = (+,−,+,−) and D = (+,+,−,−) here as ring words. Subscripts count cyclic shifts of the second word for AD and DD, and of the first for DA. The two AA classes use equal and opposite signs. The ten rotation classes obey

    AD₀ = AD₁                 DA₀ = DA₁
    DD₀ + DD₂ = DD₁ + DD₃
    AA₊ + AA₋ + DD₀ + DD₂ = 2(AD₀ + DA₀).

To see this, average each monomial over simultaneous rotations. Within-ring terms depend only on the ring type. Mixed A and D correlations vanish since a half-turn fixes A and negates D. Opposite relative phases cancel the cross term for AA and DD. The executable test checks every monomial on all 36 assignments. The identities permit a spatial effect at order five without establishing a nonzero coefficient or a preferred pattern. A measured violation in the Taylor limit would invalidate at least one modelling or calculation assumption.

The Lean orbit lemma checks the additive averaging step and two scalar mean identities. The PDE degree argument is on paper.

[Separated rings](QUARTER_FAR.md) give a candidate nonzero fifth-order difference after averaging relative phase.
