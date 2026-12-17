# A pressure interaction that distinguishes balanced patterns

## Claim and scope

In the [feedback experiment](QUARTER_AUDIT.md), multiply all centre positions by L, leaving both ball radii fixed. On each ring compare alternating signs A = (+,−,+,−) with adjacent pairs D = (+,+,−,−). Average the work over the four cyclic shifts of the second word, with repetitions. For sufficiently close smooth approximations of the polynomial template, sufficiently large fixed L, and then sufficiently small positive time, the predicted ordering is

    mean work(DD) < mean work(AD), mean work(DA) < mean work(AA).

Both mixed means are between the two extremes. This is an analytic short-time calculation, pending independent review. It gives neither a threshold for the original spacing L = 1 nor a long-time preference. The feedback matches kinetic energy only.

## Extracting the interaction

Let Π be the Leray projection, N(u,v) = −(u·∇)v, B = ΠN(u,u), and P the integrated stretching. Derivatives below are at the initial field. Use template signs, which reverse all production signs together. Let u = Σ σᵢ Uᵢ and D = DB[B]. B is common, whereas D is linear in the signs. Write ≡ for equality modulo constant and linear responses on the balanced family. Rotation averaging removes the linear terms.

The only part of u₂ that carries nonlocal signs is D. In u₃ only DB[D] can carry sign pairs, because products of two first derivatives of velocity involve at most one local sign before projection. Expanding P‴ gives

    P‴ ≡ DP[DB[D]] + 3 D²P[B,D].

Indeed the omitted signed local part of u₁ in the second term pairs with the initial sign in the cubic and squares away. Z‴ is affine by the [locality argument](QUARTER_AUDIT.md#rotation-delays-the-first-possible-spatial-effect). The fifth coefficient of work therefore equals νP‴/60 modulo common terms after rotation averaging.

## Source and receiver

On a unit ball set b = ΠN(U,U), d = DB_U[b]. Write S = 2∫ U_z b_z. The tensor ∫(U⊗b+b⊗U) has diagonal (−S/2,−S/2,S) by axisymmetry and ∫U·b = 0. With G = 1/(4π|x|), the exterior field of −Π div T is −∇∂ᵢ∂ⱼG * Tᵢⱼ. The source tensor is compact. Its leading contribution to ∂z d_z at equatorial distance r is

    −(3S/2) ∂zzzz G = −27S/(8πr⁵).

A copy of radius ρ scales S by ρ². For the receiver define M(x) = (−x/2,−y/2,z) and

    R = DP_U[DB_U[M]] + 3 D²P_U[b,M].

Here use the local cubic stretching integral for derivatives involving M. Uniform incident velocity gives zero response by inversion parity of U and b. The incident gradient is symmetric and trace-free outside its source. Averaging it around the receiver axis leaves M times its zz component. R scales as ρ⁰ since b scales as ρ⁻¹, M as ρ and the three spatial derivatives cancel the volume factor.

For clarity about the far-field error, on any fixed receiving ball a remote b is O(L⁻⁴) in every fixed spatial derivative norm by the differentiated Newton kernel. Replacing B by self b inside a source changes its remote D by O(L⁻⁸), since the error is multiplied by a compact U before another remote projection. In DB[D], a product at ball k involving D from j ≠ k is O(L⁻⁴). Reading that product after projection at a third ball costs another O(L⁻⁴). Products with j = k are sign independent. Local projections of the compact errors are bounded in fixed Sobolev norms by the bounded Fourier multiplier and smooth cutoffs. Thus only the direct incident field contributes at order L⁻⁵. Taylor expansion through the gradient leaves O(L⁻⁶), including the next source moment. The constant part vanishes against the self receiver, and multiplying it by any remote correction to b costs O(L⁻⁸).

## Exact polynomial calculation

The [rational solver](test_quarter_far.py) uses w = x²+y² and velocity (r h,0,k) in cylindrical components, with r = √w. For stream potential ψ set h = −ψ_z, k = 2(ψ+wψ_w). Then η = ωθ/r = h_z−2k_w = −Δ₅ψ with Δ₅ = 4w∂ww+8∂w+∂zz. Use ψ = z(1−w−z²)₊⁴. For b and DB_U[M] respectively the sources for −Δ₅ are −U·∇η and −M·∇η, as also checked by directly curling the advection. Regularity on the axis and decay select the whole-space solution. For a homogeneous harmonic H of degree l and q = w+z², a source qʲH inside the ball and zero outside gives the interior solution

    H [(2l+2j+5)/(2l+3) − q^(j+1)] / [2(j+1)(2l+2j+5)].

The boundary value and radial derivative match a multiple of H |x|^(−2l−3) outside. The solver decomposes each degree by repeated Laplacians and checks the reconstructed PDE. Since P = ∫wη²h and M has zero curl, the mixed term 3 D²P_U[b,M] is −3∫wηη_b. Exact integration gives

    S/π = 159987531776/106992551791125
    R/π = 2046820352/10756263375.

For smooth examples take common radial smoothing with compact support as in the earlier calculation. Convergence of U in H³ gives convergence of b and DB_U[M] in H² by boundedness of Π and the product rule on fixed supports. Thus both strict signs persist.

## What selects the pattern

Relative rotation averaging removes every cross-ring pair since each ring sums to zero. Within one ring the contribution to the fifth work coefficient, up to a common offset and O(L⁻⁶), is

    −(ν/60) (27 S R / (8π)) 2ρ² Σ_{i<j} σᵢ σⱼ / distance(i,j)⁵.

The factor two counts both directions. With side weight a and diagonal weight b, the sum is −4a+2b for A and −2b for D. The difference 4(a−b) is positive. Thus D costs less on average at this order on either ring. This does not imply that every relative phase wins.

Lean verifies the scalar sign, phase cancellation and ordering conditional on the reduction. The exact integrals are Python checks. The pressure expansion, PDE reduction and smooth limiting argument are on paper.

## Fixed relative orientations and five switches

Replace the second seed (2,1,4) by (2,1,h), h ≥ 0, before dilating all positions by L. For each fixed height the distances grow with L even at h = 0. A label XYk means word X on the unit balls, word Y shifted left by k positions on the smaller balls. Indices follow positive quarter-turns from each seed. X and Y are A = (+,−,+,−) or D = (+,+,−,−). The comparison allows simultaneous rotations and global sign reversal at this order.

For undilated centres let d be squared horizontal separation, z vertical separation and x = z². The general fourth vertical derivative of 1/r gives the kernel

    K(d,x) = (24x² − 72dx + 9d²) / (d+x)^(9/2).
    score = Σ_{i<j} (ρᵢ² + ρⱼ²) σᵢ σⱼ K(dᵢⱼ,zᵢⱼ²).

Each ordered source contributes its squared radius. The fifth work coefficient, modulo a common term, is −νSR L⁻⁵ score/(160π) + O(L⁻⁶). Thus larger score means less work at leading order. Only the receiver-axis component of the incident strain survives its axial average, also for oblique incidence. This formula recovers the same-ring calculation at x = 0.

The [interval certificate](test_quarter_angle.py) groups all 36 assignments into eight coefficient vectors. In order of increasing h, the maximizing vector changes as follows.

| Height enclosing the switch | Before | After |
|---|---|---|
| 0.50244–0.50245 | DD0 | DD1 |
| 0.51472–0.51474 | DD1 | AA1 |
| 0.72024–0.72025 | AA1 | DD2 |
| 2.21253–2.21257 | DD2 | DD3 |
| 2.60733–2.60738 | DD3 | DD0 |

In particular h = 0.6 selects opposite alternating words even though alternating loses on average over orientations. At h = 4 the best leading score occurs for aligned adjacent pairs. Neither statement assumes the result at L = 1. At the five exact ties the leading score cannot choose between its two maximizers. No uniform finite-L switch location follows from this argument.

### How completeness is checked

The code multiplies scores by four for integral radius weights. On [0,16] it recursively partitions closed intervals, discarding a vector only if one competitor strictly beats it over the entire interval. Integer square roots enclose each radical from both sides and integer division rounds the score bounds outward. In each surviving two-way bracket the endpoint differences have opposite signs and the new minus old derivative is strictly positive throughout. The derivative for cross-ring pairs is

    ∂h K(d,h²) = h (−120h⁴ + 600dh² − 225d²)/(d+h²)^(11/2).

For h ≥ 16 and d between 2 and 26 the kernel is positive and decreasing in d. Twice the numerator of its d derivative after clearing (d+x)^(11/2) is −360x²+540xd−45d². Bounding each cross term between zero and 24/16⁵ rules out every non-DD vector by the fixed within-ring gap. The DD scores share the same within-ring part. Their cross terms are proportional to ±(K(2,x)−K(26,x)) or ±(K(8,x)−K(20,x)). The larger interval contains the smaller strictly, so DD0 wins throughout the tail.

Lean checks the tail polynomial signs and nested difference comparison. The interval partition and enumeration are Python checks. The physical interpretation is conditional on the pressure calculation above.

## First correction for finite ball radii

The leading score depends on one source moment and one receiver response. To go one order further in even powers of 1/L, let H₂ and H₄ be axisymmetric harmonic polynomials normalized to zⁿ/n! on the axis. With w = x²+y²,

    H₂ = z²/2 − w/4
    H₄ = (z⁴ − 3wz² + 3w²/8)/24.

Set Sₙ = ∫(U⊗b + b⊗U) : Hess Hₙ and let Rₙ be the earlier receiver functional applied to ∇Hₙ. In particular S₂ = 3S/2 and R₂ = R. These normalizations matter. For an incident harmonic potential the degree-n term after axial averaging equals Hₙ times the nth vertical derivative at the centre. For the source, apply the same expansion to G evaluated at displacement minus the local source coordinate, then take the two source derivatives. The sign is positive for both even degrees. Inversion symmetry removes odd degrees on both sides. Differentiating the harmonic expansions is legitimate on fixed closed balls for sufficiently large L. Terms involving a second remote projection or a remote correction to b were bounded by O(L⁻⁸) above and hence cannot contribute through L⁻⁷.

The rational solver gives the following limiting polynomial-profile ratios.

    a = S₄/S₂ = 767431/7316496
    b₄ = R₄/R₂ = −36614846/166860925.

The source scales as ρⁿ and the response as ρⁿ⁻². Thus in the score for a pair with radii p,q replace K by

    K + L⁻² C(p,q) K₆
    C(p,q) = [a(p⁴+q⁴) + 2b₄ p²q²]/(p²+q²)
    K₆(d,x) = (720x³ − 5400dx² + 4050d²x − 225d³)/(d+x)^(13/2).

Here K₆ is the sixth vertical derivative of inverse distance. The resulting work coefficient has absolute remainder O(L⁻⁸), after restoring the overall L⁻⁵ prefactor. The ratios are exact for the polynomial integrals. Smooth profiles sufficiently close in H³ preserve strict comparisons by continuity, with their own moment ratios.

### A tunable cancellation

For equal radii C(p,p) = p²(a+b₄) < 0. For p = 1 and q = 1/2 it is positive but below 1/700. For the limiting moments it vanishes at a unique q between 0.50446 and 0.50447. Lean proves this from the rational constants by monotonicity and the intermediate value theorem. At this radius the cross-ring L⁻⁷ term vanishes for every orientation and height. The L⁻⁵ interaction remains and the within-ring corrections persist. Smooth approximation shifts the tuned value continuously.

### Motion of the five boundaries

For each switch let Δ be the incoming score minus the outgoing score, and Δ₆ the same difference for the correction alone. The leading crossing h₀ has positive Δ′. The two-term crossing therefore moves by −Δ₆(h₀)/Δ′(h₀) times L⁻² to first order. The interval calculation encloses those multipliers in increasing order of h₀.

| Switch | Multiplier interval |
|---|---|
| DD0 to DD1 | [0.003338, 0.003340] |
| DD1 to AA1 | [0.004187, 0.004190] |
| AA1 to DD2 | [−0.033987, −0.033985] |
| DD2 to DD3 | [0.004784, 0.004789] |
| DD3 to DD0 | [0.004175, 0.004181] |

Thus the predicted alternating interval narrows by between 0.038172 and 0.038177 times L⁻² at first correction. These are asymptotic coefficients for the limiting moments, not error bars at L = 1. No uniform bound on the remaining terms at the original spacing has been established.

## What survives the tuning?

Here order refers to inverse separation L, always in the same fifth time coefficient of work. The first correction can be tuned away. The next two radial coefficients cannot both disappear with it.

### A finite direct interaction

For a unit axis n write the template as curl[(n·x)(n×x)φ]. For a homogeneous harmonic test H of degree m, both the source functional ∫(U⊗b+b⊗U):Hess H and the receiver functional evaluated on ∇H are linear in H and cubic in U. This includes the projected terms because the Leray projection is linear and commutes with rotations. Each functional is therefore a polynomial of degree six in the components of n.

On the unit sphere, rotations fixing n allow H to be replaced by its axial average. That average is determined by H(n) since the regular axisymmetric solid harmonic of a given degree is unique up to scale. Rotating the whole configuration shows that the proportionality factor is independent of n. For m > 6 a nonzero multiple of H(n) cannot be the restriction of a polynomial of degree six. For example apply the assertion to the real part of (x+iy)^m on the equator and compare Fourier frequencies. Odd degrees vanish since replacing n by −n leaves U unchanged. Degree zero has zero gradient. Hence only 2, 4 and 6 survive, for any common smooth radial profile.

Taylor expansion of the Newton kernel between two disjoint closed balls converges with derivatives because their radii sum to less than the centre distance. Expand first at the source and then at the receiver. Each expansion terminates after applying its respective functional. With G = 1/(4πr), the direct ordered term in P‴ from radius p to q is exactly

    − Σ_{l,m ∈ {2,4,6}} S_l R_m p^l q^(m−2) ∂z^(l+m) G.

This term uses the isolated b at both ends and the local receiver test. It excludes subsequent projections to other balls. The finite formula itself does not require large L.

### Why further projections enter later

For an incident potential H_l and an outgoing harmonic test H_m, the intermediate ball contributes a moment

    2∫ U_i (∂ⱼ H_l) (∂ᵢ∂ⱼ H_m).

This intermediate functional is linear in U, distinct from the cubic source and receiver functionals. No upper cutoff on intermediate degrees is assumed. U is odd and the two differentiated factors have degrees l−1 and m−2. Constants vanish. Degree m = 1 has zero Hessian. For l = 1 integrate by parts against divergence-free U. Odd l+m vanish by inversion parity. For (2,2), ∫U_i x_j = 0 because integration by parts against the curl gives a component of the integral of the vector potential, proportional to n × n by radial symmetry. Thus l+m ≥ 6. A remote input from a compact stress starts with two derivatives of G and contributes O(L^(−3−l)) at incident degree l. A distant final test starts at degree two because it kills uniform velocities. The outgoing leg costs O(L^(−3−m)). The combined order is at most O(L⁻¹²).

In the quadratic response above this covers both a remote correction to b at the source and projecting DB[D] from another ball to the final DP test. If both legs at the mixed D²P term are exterior potential gradients, the term vanishes because stretching contains two vorticity factors. If D is local there, its sign cancels the local initial sign. Further remote legs obey the same bounds on fixed disjoint balls. Hence the direct formula gives all varying coefficients through L⁻¹¹ under this expansion. It does not isolate the entire L⁻¹³ term.

### Algebraic obstruction to cancelling two successive orders

For the polynomial moments put c = S₆/S₂ = 117593/95114448 and d = R₆/R₂ = −154733/74855235. Use a and b₄ as above, with the larger radius one and squared smaller radius t. Add both directions and divide by the positive leading radial weight. For the kernels ∂z⁶, ∂z⁸ and ∂z¹⁰ of inverse distance the respective multipliers are

    C₇ = [a(1+t²)+2b₄t]/(1+t)
    C₉ = c(1−t+t²)+(a b₄+d)t
    C₁₁ = [2a d t² + c b₄ t(1+t²)]/(1+t).

Elimination gives

    C₉ = (c/a)(1+t) C₇ − (36795260913861909871/1739972710443773005200)t.

For t > 0, C₇ ≤ 0 implies C₉ < −0.021t. At the tuned radius C₉ is about −0.005382. C₁₁ is strictly negative for every positive t. These statements concern radial coefficients. An angular kernel or a signed sum can separately vanish. At equatorial separation the eighth derivative is nonzero, so the surviving coefficient has a direct geometric witness.

[Lean](QuarterAudit.lean) verifies the elimination, strict inequality and eleventh-order sign from the stated constants or signs. [Exact arithmetic](test_quarter_far.py) computes the sixth moments and tests the eighth and tenth zeros. The harmonic cutoff, projection estimates and PDE reduction are paper arguments. The strict obstruction persists by continuity for sufficiently close smooth profiles.

### Direct-only diagnostic at finite spacing

The [floating-point evaluator](test_quarter_angle.py) sums all nine ordered moment pairs in each direction using the Legendre recurrence. At height 4 and L = 1, DD0 still leads. At height 0.6 and L = 1, DD0 scores 3.16275 against 2.93447 for runner-up AA0. At the same height and L = 1.5, AA1 leads DD2 (scores multiplied by L⁵ are 0.2760 and 0.2396). The near pair at L = 1 has clearance √2.36 − 1.5, only about 0.036. This is a sensitive test for the omitted intermediate paths. These scores are diagnostics of the direct formula, not certificates for the full PDE.
