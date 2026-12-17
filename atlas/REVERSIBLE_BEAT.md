# Formation of an invisible joint correlation from independent phases

Take the [prime beat](PRIME_BEAT.md) or any d ≥ 2 angular frequencies
with Δ = k·ω > 0 and k_i = ±1. All angles are in radians. Start from
independent uniform phases. Prescribe the joint feedback

    θ′ = ω − (g/d) k sin Φ,     Φ = k·θ mod 2π,     g ≥ 0.

Then Φ′ = Δ − g sin Φ. The feedback explicitly supplies the interaction
pattern k. The calculation derives the formation of correlation from
independence given this pattern. It does not derive the pattern itself.

## Every proper marginal stays uniform

Use Φ and any d−1 original coordinates as torus coordinates. This
integer change of variables has determinant ±1. Initially the latter
coordinates are independent uniform even conditional on Φ₀. Each
is translated by an amount depending only on Φ₀ and elapsed time.
Thus every proper instantaneous coordinate marginal stays independent
uniform. The conditional law along each fibre is Haar, so changes in
the full density relative to uniform are exactly changes in the phase
density. This does not hide a time history from a velocity sensor.

## Exact solution and a false lock

Write z = exp(iΦ). Then z′ = iΔz + g(1−z²)/2. Define κ = g²−Δ²
and x = √|κ|. Use the following real pair:

| Regime | u | h |
|---|---|---|
| κ > 0 | cosh(xt/2) | sinh(xt/2)/x |
| κ = 0 | 1 | t/2 |
| κ < 0 | cos(xt/2) | sin(xt/2)/x |

Set A = u+iΔh, b = gh. The matrix with rows (A,b) and (b,conj A)
has determinant one. It is the exponential of t/2 times the matrix
with rows (iΔ,g) and (g,−iΔ), whose square is κ times the identity.
Taking the ratio of the evolving components starting at (z₀,1) gives

    z(t) = (A z₀+b)/(b z₀+conj A).

Since |A| > |b|, expansion of the reciprocal denominator in nonnegative
powers of z₀ converges absolutely. Uniform averaging keeps only the
constant term b/conj A. In particular the joint order parameter satisfies

    R = |E exp(iΦ)|,     R² = b²/(1+b²).

Below threshold g < Δ, R peaks at g/Δ and returns to zero at
T = 2π/√(Δ²−g²). The matrix at T is minus the identity, so the collective
angle returns pointwise and the full phase law is uniform again. Individual
angles can still advance. At g = 0.999 Δ the peak is 0.999 despite the
absence of any fixed phase. At equality g = Δ, 1−R² decays as 4/(g²t²).
Above threshold it decays exponentially at rate √κ. The instantaneous
proper marginals are identical in all three cases.

## A reversible completion and its cost in hidden coordinates

On the cotangent bundle introduce momenta p and Hamiltonian

    H(θ,p) = p·ω − (g/d)(k·p) sin Φ.

Hamilton's equations give the prescribed phase flow and p′ = g P k cos Φ
where P = k·p/d. Consequently P′ = g P cos Φ. The map
(θ,p) ↦ (π k/d − θ,p) is an involution reversing time. Since k·k = d it sends Φ to π−Φ. The phase
velocity is unchanged and the momentum velocity flips. This autonomous
model already has a time parameter. H is linear in p and unbounded
below. The construction supplies a mathematical reversible extension,
without identifying p as a physical energy reservoir.

Let J = ∂Φ(t)/∂Φ₀. Differentiation gives J′ = −g cos Φ J. Hence J q = 1
for the multiplier P(t) = q P(0), q(0) = 1. The remaining momentum
components perpendicular to k are fixed. In the torus coordinates above
the angle map has triangular Jacobian with determinant J. The full
phase-space volume factor is J q = 1. Differentiating the fractional
linear formula on the unit circle gives

    q = |b z₀+conj A|²,     E q = 1+2b² = (1+R²)/(1−R²).

The full angle density at the transported point equals q relative to
uniform. Because every individual angle stays uniform, the total
correlation in nats (relative entropy to the product of marginals) is

    E log q = log(1+b²) = −log(1−R²).

Indeed the nonconstant terms in log(1+b z₀/conj A) average to zero by
the absolutely convergent series. At R = 0.999 the mean multiplier is
about 999.5 and the total correlation about 6.22 nats. Both can return
to baseline without erasure. The mean multiplier concerns sensitivity
of the hidden coordinate, not mean signed momentum. P(0) = 0 stays
zero. For nonzero initial magnitude bounded below, unbounded alignment
cannot coexist with a common finite bound on |P| in this lift.

If E q ≤ M then R² ≤ (M−1)/(M+1). The averaging measure matters.
For final angle density ρ relative to normalised uniform volume μ,

    ∫ ρ dμ = 1,      E_initial q = ∫ ρ² dμ.

The second identity follows by changing variables with Jacobian J.
The same distinction explains why E_initial log q uses ρ log ρ.
The momentum equation is for an individual trajectory. Density along
that trajectory satisfies the same scalar ODE with different initial data.

## Which part is forced by symplectic geometry?

At fixed time suppose any differentiable canonical map on the same
cotangent bundle projects to this exact angle evolution independently
of the initial momenta. Its derivative has blocks [D,0; C,E] in local
angle and momentum coordinates. Preservation of the canonical pairing
between an angle perturbation and a pure momentum perturbation forces
DᵀE = I. The phase relation k·θ_final = Φ_t(k·θ_initial) gives
Dᵀ k = J k, hence E k = k/J. Thus a pure initial momentum perturbation
along k is amplified by q in every such symplectic realisation. A
momentum translation can change the actual momentum without changing
this derivative. The ceiling above is therefore a sensitivity bound
even beyond the linear Hamiltonian example. This argument assumes
momentum-independent angle evolution and no additional canonical pairs.

For contrast, a volume-preserving map of the compact phase torus alone
keeps an initially uniform joint law uniform by change of variables.
In that case E exp(iΦ) remains zero. Invertibility alone does not impose
this restriction. Here phase volume contracts in some regions while
the extended volume is preserved.

## Scope of verification

[Lean](ReversibleBeat.lean) checks the lifted derivative identities,
infinitesimal compensation, reflection, algebraic cone and multiplier
identities, antipodal averaging and the finite sensitivity ceiling. [Tests](test_reversible_beat.py)
check the matrix solution against uniform quadrature, inverse composition,
the angular Jacobian and the subcritical return for the ten-prime example.
The ensemble, Hamiltonian and entropy derivations are paper arguments.
No irreversible write or thermodynamic cost follows from R alone.
