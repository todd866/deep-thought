# What can one observed coherence certify?

Take independent uniform angles on the d-torus in radians and
Φ = k·θ with k_i = ±1. Let R = |E exp(iΦ_final)|. In fixed canonical
coordinates, let the input momentum ball have radius r > 0, the output
momentum bound be M and Q = M/r. Assume the bound holds throughout
the image of the product of the torus and the input ball.

| Information or model constraint | Necessary inequality |
|---|---|
| Full [Adler phase map](BOUNDED_BEAT.md) at the observation time | Q ≥ (1+R)/(1−R) |
| Canonical map with collective angle Φ_final = f(Φ_initial) for a circle diffeomorphism | R ≤ sinc(π/Q) |
| Volume preservation alone, with independent uniform momenta in the input ball | R ≤ sinc(π/Q^d) |

Here sinc(a) = sin(a)/a. The second line gives a sharp supremum in its
class. The last line is only a necessary bound. No bound is inferred
without assumptions on preparation and dynamics.

## A bounded density has limited first harmonic

If the output phase density relative to normalised circle measure is
bounded by C ≥ 1, rotate its mean direction to zero and fold by averaging
the density at x and −x. The result u on [0,π] integrates to π.
Set a = π/C. On [0,a] the product u(x)(cos x−cos a) is bounded above
by C(cos x−cos a). Elsewhere it is nonpositive. Integration and Ca = π
yield R ≤ C sin(a)/π. Equality requires saturation on the central arc
and zero off it, up to null sets when C > 1.

Under volume preservation the final joint density is bounded by the
reciprocal initial ball volume relative to normalised angle volume
times momentum volume. Integrating over the final ball gives angle
density at most Q^d. Replacing any one coordinate by Φ is unimodular,
so the same cap holds after integration over the other angles.

## A stronger bound from a single projected phase map

Assume the map S on the same cotangent bundle is symplectic and the
output collective angle equals f(Φ) on the full input region, independent
of all other angles and momenta. The other output angles may depend on
momenta. Locally, Hamiltonian vector fields obey
DS X_(Φ∘S) = X_Φ ∘ S by preservation of the symplectic form.
Since X_Φ = (0,−k) and X_(Φ∘S) = f′(Φ) X_Φ, the derivative sends
(0,k) to (0,k/f′). Integrating along a momentum diameter parallel to k
gives endpoint separation 2r/|f′| ≤ 2M. Hence the output phase density
1/|f′| is bounded by Q. The angle is circle-valued but its local
differentials agree on overlaps. The argument does not need a global
real-valued angle function.

## A different map giving the same R

For Q > 1 take a = π/Q. Smooth the uniform probability on [−a,a] by
circle convolution with the positive Poisson kernel
(1−λ²)/(1−2λ cos x+λ²), 0 ≤ λ < 1, relative to normalised angle measure.
Its Fourier coefficients are λ^|j| by geometric series. The resulting
density ρ is smooth, positive and bounded by Q. Its first moment is
λ sinc(a), so every R strictly below the bound is realised by setting
λ = R/sinc(a).

Define the increasing degree-one lift G(y) = ∫₀ʸ ρ(u) du and f = G⁻¹.
The image of uniform phase under f has density ρ. On the full torus set

    Θ(θ) = θ + k (f(Φ)−Φ)/d.

The displacement is periodic. Its derivative is identity transverse
to k and f′ in the k direction. The cotangent map sends p to
(DΘ)^(−T) p and preserves the canonical one-form by substitution.
The maximal momentum multiplier is bounded by Q. The construction
also preserves all proper uniform instantaneous angle marginals by
conditional translation on each fibre.

This is a snapshot construction. A time-dependent Hamiltonian can
implement it using the interpolation f_s = (1−s) id + s f, 0 ≤ s ≤ 1.
Each derivative is at least 1/Q. For Θ_s defined accordingly, use
H_s(θ,p) = p·(∂_s Θ_s ∘ Θ_s⁻¹)(θ). Hamilton's equations give the
cotangent lift. A smooth momentum cutoff equal to one on a neighbourhood
of the radius-M ball bounds the Hamiltonian without changing the selected
trajectories. No autonomous realisation or cost of control is assumed.

## A discriminating measurement

At R = 0.999 the original map requires Q ≥ 1999. For the broader projected
class Q = 40 fails and Q = 41 suffices. This follows by bounding sinc
between 1−a²/6 and 1−a²/6+a⁴/120 at these arguments. Align the first
moment directions. The original fractional linear map has second moment
R² by the same constant-term argument as for its first moment. The new
map has second moment

    λ² sinc(2a) = R² a cot(a).

At Q = 41 the gap is about 0.001954. Absolute measurement error below
half this gap separates these two calibrated examples. It does not
identify arbitrary mechanisms. This second harmonic uses the full joint
phase, so it remains inaccessible from proper coordinate marginals alone.

[Lean](CoherenceCap.lean) treats the folded integral inequality for
continuous densities and the diameter arithmetic. The pointwise integral
proof also applies to bounded measurable densities. [Tests](test_coherence_cap.py)
check the rational brackets and numerically integrate the smoothed arc.
The symplectic and transport reasoning is on paper.

## From several harmonics to a robust lower certificate

Fix a phase frame and let c_j be the real part of the jth moment.
The nonnegative polynomial |Σ_{l=0}^{n−1} exp(ilΦ)|²/n has uniform
mean one. Its mean under any law with density cap C is therefore ≤ C.
Expanding gives the directly observable certificate

    C ≥ 1 + 2 Σ_{j=1}^{n−1} (1−j/n) measured_c_j − (n−1) ε

for absolute errors ≤ ε per real moment in that frame. The sum of
the nonconstant weights is n−1. Use C = Q for the collective circle map
class, or C = Q^d under the volume-only hypotheses. No particular
shape of the output density is needed. Frame uncertainty must be
included in the errors.

For the aligned Adler moments c_j = R^j the noiseless certificate equals

    (1+R)/(1−R) − 2R(1−R^n)/(n(1−R)²).

Thus the full radius lower bound can be approached from observations
alone within the collective circle map class. At R = 0.999 the first
63 harmonics give 62.656, the first 1,023 give 748.243, and the first
4,095 give 1,519.307, rounded to three decimals. With noise, more
harmonics need not improve the bound. One may take the maximum over
available prefixes under simultaneous error guarantees. The exact
rational tests check the sum and noise subtraction.
