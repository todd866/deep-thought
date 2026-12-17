# Which part of velocity must grow?

Consider a smooth unforced incompressible solution on ℝ³ up to a hypothetical first singularity T. Assume continuity in H² on compact time intervals and sufficient regularity for the differentiated energy identity and integrations by parts. Use Euclidean vector norms. No novelty claim is made.

## A whole-space test without a cutoff

At one instant choose any centre z. Write u = A+B with

    A(x) = [u(x)+u(2z−x)]/2,    B(x) = [u(x)−u(2z−x)]/2.

Here even and odd mean componentwise parity in fixed coordinates. Both pieces are divergence-free. Define m(t) = inf_z ‖B‖∞. This measures distance in sup norm from the union of the even subspaces. For fixed z, subtracting any even field leaves the same odd projection, whose norm cannot exceed that of its input. Choosing A attains that distance for that z. The infimum need not be attained. It is measurable by continuity in time at each fixed z.

**Necessary condition.** With L = log((T−t₀)/(T−t)), first breakdown requires

    liminf as t ↑ T of (1/L) ∫ₜ₀ᵗ m(s)² ds ≥ ν/16.

In particular, finite integrated squared asymmetry rules out breakdown under the assumptions. The estimate needs no time derivative of the optimizing centre. It is compatible with large local gradients. The ordinary unsplit estimate gives a better constant when m is comparable to ‖u‖∞. One may take the pointwise minimum of the two bounds.

## Calculation

Use summation over spatial indices and define

    I(X,Y,Z) = ∫ (∂ₖ Xⱼ)(∂ⱼ Yᵢ)(∂ₖ Zᵢ) dx.

Writing Y₀ = ‖∇u‖₂² and D = ‖Δu‖₂, the differentiated energy identity is Y₀′/2 = −I(u,u,u)−νD². Gradients of A are odd and gradients of B even, so exactly four terms can survive. In each term transfer the derivative from B by integration by parts.

| Term | Integrand after removing the derivative on B | Bound in units of ‖B‖∞ |
|---|---|---|
| I(B,A,A) | −Bⱼ ∂ⱼ Aᵢ ΔAᵢ | ‖∇A‖₂ ‖ΔA‖₂ |
| I(A,B,A) | −Bᵢ ∂ₖ Aⱼ ∂ⱼ∂ₖ Aᵢ | ‖∇A‖₂ ‖ΔA‖₂ |
| I(A,A,B) | −Bᵢ (ΔAⱼ ∂ⱼ Aᵢ + ∂ₖ Aⱼ ∂ₖ∂ⱼ Aᵢ) | 2 ‖∇A‖₂ ‖ΔA‖₂ |
| I(B,B,B) | −Bⱼ ∂ⱼ Bᵢ ΔBᵢ | ‖∇B‖₂ ‖ΔB‖₂ |

In the first and last rows the omitted transport integral is zero by div B = 0. In the second, ∂ₖ div A = 0. The Hessian and Laplacian have equal L² norms by integration by parts. Orthogonality of the parity components for both derivative norms and two-dimensional Cauchy–Schwarz give

    |I(u,u,u)| ≤ 4 m √Y₀ D,
    (log Y₀)′ ≤ 8 m²/ν.

Complete the square in D before dividing by Y₀. Zero enstrophy gives the trivial finite-energy solution. Apply the [Leray gradient rate, equation (1.2)](https://archive.intlpress.com/site/pub/files/_fulltext/journals/cms/2020/0018/0008/CMS-2020-0018-0008-a008.pdf) to obtain log(Y₀(t)/Y₀(t₀)) ≥ L/2−C. This gives the stated threshold. No near/far split enters it.

## Limits and checks

An even velocity snapshot has zero integrated cubic production, but its quadratic advection is odd and can have nonzero solenoidal projection. The periodic example u = (0,2 cos x,2 cos y) generates an imaginary z-component at wave vector (1,1,0). Pressure cannot remove that component. Instantaneous cancellation therefore gives no persistence law. A smooth localized even velocity on ℝ³ is curl(0,0,x exp(−|x|²)), showing that the instantaneous asymmetry can vanish for nonzero finite-energy data.

[Lean](InversionBudget.lean) verifies the abstract parity expansion with J acting as negative reflection on velocity, a separate trilinear estimate useful for vorticity, the combination of the four scalar bounds, square completion and integrated comparison. The PDE identities, norm inequalities, measurability and blow-up rate remain analytical inputs. [Fourier tests](test_inversion_budget.py) check the identities on periodic examples with Gaussian integer coefficients. They are algebra checks, not simulations or evidence of singularity formation.

For the [segment estimate](STRETCH_BUDGET.md#compare-the-pair-term-directly-with-viscosity), J instead reflects vorticity componentwise. Its paired kernel is invariant because the separation direction enters twice. The same parity expansion applies separately to that near term. Mixing the velocity and vorticity parity conventions would interchange which component is dangerous.

## Beyond inversion

Let J act on velocity by (Ju)(x) = Rᵀ u(Rx+a) for any orthogonal R and translation a. The transpose rotates vector components back into the original coordinates. Define

    m_rigid(t) = inf_J ‖u+Ju‖∞ / 2.

The inversion test uses the subfamily R = −Id. The same necessary liminf bound ν/16 holds for this smaller discrepancy, including when the optimizing transformations change in time. In particular, an arbitrary time-varying family of approximate sign reversals with square-integrable discrepancies excludes a first singularity under the preceding assumptions.

To see this, put v = Ju and d = u+v. Orthogonality, the chain rule and change of variables preserve divergence, the derivative norms and the full contraction I(v,v,v) = I(u,u,u). Expanding d gives

    2 I(u,u,u) = I(d,u,u) − I(v,d,u) + I(v,v,d).

The middle terms cancel telescopically. In the first term move the derivative from d and use div d = 0. In the second use div v = 0. In the third both product-rule terms remain. The same three estimates as in the table give factors 1,1,2 times ‖d‖∞ √Y₀ D. Dividing by two and taking the infimum proves the claim. No assumption J² = Id is needed. This bound beats the direct estimate with coefficient ‖u‖∞ only if m_rigid < ‖u‖∞/4.

### A symmetry of order four that no involution detects

Take two squares of centres obtained by rotating (3,0,0) and (2,1,4) by successive quarter-turns about the vertical axis. Around each centre c in a layer place the field

    (−1)^j φ_ρ(|x−c|²) [e₃ × (x−c)],

where j = 0,1,2,3 is its quarter-turn index, ρ equals 1 and 1/2 respectively on the two layers, and φ_ρ(s) = exp(−1/(ρ²−s)) below ρ² and zero otherwise. Each field is smooth and divergence-free by tangency to spheres. Their supports are disjoint closed balls. The sum is nonzero with finite energy.

A quarter-turn Q takes the field to its negative, so the cubic integral vanishes. Any isometry taking the field to either sign must preserve its support. The radii distinguish layers. The [exact distance check](test_rigid_budget.py) exhausts 24² possible layer permutations, leaving only the four common rotations. The centres affinely span space, so their images determine a rigid motion uniquely. Only Q and Q³ reverse the signs, both of order four.

Even the infimum over involutions is positive. A sequence approaching perfect reversal has bounded translations, since escaping translations separate the compact supports. A subsequence converges by compactness of the orthogonal group. The involution condition is closed, and the transformed fields converge uniformly by compact support and uniform continuity. This would give a reversing involution, which is impossible.

[Lean](RigidBudget.lean) verifies the telescoping identity, the scalar estimate and the infimum step for positive derivative norms. Zero derivative norms already force zero production under the given bounds. The continuum argument and compactness proof are on paper. This example separates two diagnostics at a single instant. Quadratic advection is invariant under the sign reversal of its input, so persistence is a separate dynamical question.

## Pressure breaks the quarter-turn symmetry immediately

For the eight-ball initial field, even a moving rigid frame fails to preserve exact sign reversal at any sufficiently small positive time. This claim concerns the velocity symmetry used to certify cancellation. Its loss does **not** prove that integrated production becomes nonzero or positive.

Take smooth compactly supported divergence-free initial velocity u₀, support K inside a closed ball of radius R, energy E₀ = ∫|u₀|²/2, and an exact sign reversal at time zero. Assume the unforced whole-space solution has a uniform expansion u(t) = u₀ + t u̇₀ + o(t) in the sup norm, with continuous u̇₀ and the decaying pressure p₀. If the velocity lies in a fixed plane, then

    liminf as t ↓ 0 of m_rigid(t)/t
        ≥ sup outside K |∇p₀| ≥ √3 E₀/(2π R⁴).

### Why a moving frame cannot help

Use any sequence of times approaching zero that realizes the lower limit. Pick rigid motions within t² of the infimum. The original sign reversal gives m_rigid(t) = O(t), so the selected motions reverse u₀ with an error tending to zero. For nonzero u₀ their translations must stay bounded, since sufficiently distant translates have disjoint support. Extract a convergent subsequence of rigid motions. Its limit J reverses u₀ and maps the support onto itself.

Fix any x outside K. Both x and its images under the selected motions are outside K eventually. At those points u̇₀ = −∇p₀ because the velocity and all its spatial derivatives vanish. The decaying solution of −Δp₀ = ∂ᵢ∂ⱼ(u₀ᵢu₀ⱼ) is invariant under the limiting spatial isometry, by covariance, uniqueness and the quadratic source. Thus J∇p₀ = ∇p₀. After division by t, the two velocity terms at x tend to the same vector, so their half-sum has limiting magnitude |∇p₀(x)|. Now take the supremum over x. No differentiable selection of frames is assumed.

### A quantitative exterior witness

Centre coordinates at the enclosing ball and rotate the velocity plane to horizontal. Test the pressure Poisson equation with H = |x|²−3x₃² on a ball of radius ρ > R. Its Hessian is diag(2,2,−4) and its Laplacian vanishes. Two integrations by parts on the compact source give 4E₀. Green's identity on the sphere gives the same integral as

    ∫ (p₀ ∂ₙH − H ∂ₙp₀) dS = ∫ ∇p₀ · [(ρ/3)∇_tan H − H n] dS.

Indeed ∂ₙH = 2H/ρ and the surface Laplacian of H is −6H/ρ². Orthogonality of normal and tangential parts gives squared test norm (5/3)∫H² dS = (16π/3)ρ⁶. Cauchy–Schwarz and area 4πρ² yield the claimed constant by taking ρ down to R. For general data replace 4E₀ by |2∫(|u₀|²−3|u₀·e|²)| for any unit axis e. An isotropic energy matrix makes this test inconclusive.

[Lean](PressureEscape.lean) checks the finite-error velocity comparison and the scalar flux bound. [Exact moment tests](test_pressure_escape.py) check the spherical constants and axis dependence. The compactness argument, pressure equation and surface identities are on paper. The exterior effect is related to the spatial asymptotic profiles studied by [Brandolese and Vigneron](https://arxiv.org/abs/0706.1489). No novelty claim is made.

[Active quarter-turn vortices](QUARTER_AUDIT.md) give a nonhorizontal application and a matched-energy feedback comparison.
