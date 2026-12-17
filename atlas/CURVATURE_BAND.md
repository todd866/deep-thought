# How much can hide below a harmonic noise floor?

Take a circle in turns, initially uniform, with velocity v(t,x) continuous
in time and twice continuously differentiable in space. Hold T > 0,
|v_x| ≤ L and |v_xx| ≤ B fixed with L,B > 0. Write ρ_t for the density.
A silent record means every complex harmonic mean of orders 1 through
K has magnitude ≤ ε throughout [0,T], where K ≥ 1 and 0 ≤ ε ≤ 1.
A receiver with that deterministic tolerance can report all zeros.

The proposed worst-case orders at time T are

| Quantity | Supremum over silent histories |
|---|---|
| Relative entropy ∫ρ log ρ | Θ(K⁻² + ε^(4/3)) |
| Excess mean momentum multiplier ∫ρ² − 1 | Θ(K⁻² + ε^(4/3)) |
| Excess peak multiplier max ρ − 1 | Θ(K⁻¹ + √ε) |

Constants depend on T,L,B. For the [collective phase lift](HIDDEN_HARMONIC.md)
set Φ = k·θ modulo one, k_i = ±1 and θ′ = k v(t,Φ)/d. Conditional
translations preserve every proper uniform marginal, so the first row
is total correlation. The multiplier refers to the inverse phase
Jacobian in the conjugate direction for the cotangent lift. These
estimates assume a single collective phase and a uniform initial law.

## Upper bounds

The log density at a final point is the negative integral of v_x along
its backward path. The derivative of that path with respect to the final
point is bounded by exp(L(T−t)). Thus ρ ≤ exp(LT) and

    ‖ρ′‖∞ ≤ D = exp(LT) B (exp(LT)−1)/L.

Write c_j for the final Fourier coefficients. Parseval on the unit
circle and the derivative bound give, for 1 ≤ m ≤ K,

    ∫ ρ log ρ ≤ ∫ (ρ−1)² = 2 Σ_{j≥1}|c_j|²
                         ≤ 2m ε² + D²/(2π(m+1))².

Use log x ≤ x−1 and unit mass for the first inequality. Take m the
smaller of K and floor(ε^(−2/3)), using K at zero error. This argument
uses only the final readings.

For peak error smooth with the continuous version of the
[harmonic window](HARMONIC_INVERSE.md). Set α = π/(m+2),
w_j = √(2/(m+2)) sin((j+1)α), j = 0,…,m. The kernel
|Σ w_j exp(2πijx)|² has integral one and first cosine moment cos α
by orthogonality and the sine recurrence. All its coefficients are
bounded by one and vanish above m. Since circle distance in turns is
at most one quarter of chord length, its mean displacement is at most
√(2−2 cos α)/4 ≤ α/4. Thus

    ‖ρ−1‖∞ ≤ D α/4 + 2m ε.

Choose m the smaller of K and floor(ε^(−1/2)), again using K for ε = 0.

## Three time-dependent flows meeting the orders

On N equal cells index j = 0,…,N−1 put u = Nx−j and

    f(x) = (c/N) σ_j sin³(2πu),     σ_j ∈ {−1,0,1},
    F(x) = ∫₀ˣ f,   ρ_t = 1 + (t/T)f,    v = −F/(Tρ_t).

Each cell has zero integral. The bump and its first two derivatives
vanish at either endpoint, so f is C². The continuity equation holds
exactly. Equivalently x+(t/T)F(x) is a strictly increasing cumulative
coordinate conserved along trajectories. Take 0 < c ≤ 1/2. The bounds
on F,f,f′,f″ are respectively O(c/N²), O(c/N), O(c), O(cN).
Twice differentiating F/ρ_t therefore bounds both velocity derivatives
by O(c/T) uniformly over N, including the term F f″. Choose a single
small positive c for the given budgets. No common third derivative
bound is assumed.

* **Exact silence.** Take all signs positive and N = K+1. Periodicity
  cancels the measured band at all times. The peak excess is c/N and
  ∫f² = 5c²/(16N²). On |f| ≤ 1/2 the entropy is at least ∫f²/3 by
  the second derivative 1/(1+f) ≥ 2/3 and zero mean.
* **Distributed noise.** For ε > 0 take N dyadic and the Rudin–Shapiro
  signs from P₁ = Q₁ = 1, P_{2N} = P_N + z^N Q_N,
  Q_{2N} = P_N − z^N Q_N. On |z| = 1 the sum of squared magnitudes
  doubles at each step, hence |P_N| ≤ √(2N). Use its coefficients as
  signs. Each Fourier coefficient of f factors into c/N², the sign
  polynomial at exp(−2πil/N) and a single-cell integral of modulus at
  most one. Thus all are ≤ √2 c/N^(3/2). The smallest dyadic N meeting
  this bound at tolerance ε has order ε^(−2/3), while ∫f² is unchanged
  from the all-positive case at that N.
* **One local peak.** Keep only the first sign nonzero. Every coefficient
  is ≤ c/N². Choose N = ceil(√(c/ε)) to retain a peak of order √ε.

These examples obey the tolerance throughout the window because all
nonconstant coefficients scale by t/T. Taking the larger lower bound
for each quantity suffices up to a factor of two. The different rows
concern separate suprema, with no requirement that a single flow
maximise them simultaneously.

## Explicit budget check and scope

For the bump above use |F| ≤ c/N², |f′| ≤ 6πc and |f″| ≤ 36π²cN.
The quotient rule with ρ ≥ 1/2 gives sufficient constraints

    T L ≥ 2c + 24π c²,
    T B ≥ 12π c + 48π c² + 144π² c² + 576π² c³.

These conservative polynomials vanish with c, so a common choice exists.
The constructions prescribe a time-dependent interaction and do not
establish spontaneous selection of the pattern. The noise model bounds
each complex mean separately. A shared total noise budget is different.

[Lean](CurvatureBand.lean) checks the pointwise entropy inequality,
finite spectral splitting, polynomial recursion energy and a scale
inequality. The passage to Fourier series, transport and sharpness are
paper arguments. [Tests](test_curvature_band.py) evaluate the signs,
density, continuity equation and finite sampled spectra.
