# Same paths, different one-bit records

Take n ≥ 3 angles on the torus, with normalised circle measure. Each local
reader returns one sign, balanced under a uniform angle. In both models
below every proper subset of angles is independent uniform. Yet the models
lie on opposite sides of the [single-block memory threshold](PARITY_LEDGER.md).

| Stationary ensemble | Best parity error after a possible sign flip |
|---|---:|
| Uniform within levels of one integer phase sum | At least 0.21 for every balanced local reader |
| Smooth product modulation below | Less than 0.10 with cosine signs |

Indeed expanding the indicator of any output word gives its probability
as 2^(−n) times (1 + c times the product of its signs), where c is the
expected sign product. All lower moments vanish. After orienting the
last bit, the effective parity noise is (1−|c|)/2. The exact integer
[threshold test](phase_parity.py) gives G(.21) > 1/2 > G(.10). Thus the
third state pays off only in the second example under the blank-start
ledger. The threshold changes if earlier answers can persist.

## What one phase relation cannot do

Let L = Σ wᵢ θᵢ modulo 2π with nonzero integer weights. Choose any law
for L, even a point mass, then take uniform Haar measure on its whole
fibre. Translation by the kernel preserves each conditional law. Every
proper coordinate projection of the kernel is surjective since a missing
angle can solve the relation. This proves the marginal claim.

The only surviving Fourier indices are integer multiples of w. Indeed a
character trivial on the kernel factors through the circle via L. For
balanced sign functions fᵢ the zero term vanishes, so

    |c| ≤ Σ_{k≠0} ∏ᵢ |f̂ᵢ(k wᵢ)| ≤ 0.58 (2/π)^(n−3).

For measurable readers one can first use bounded Fejér approximants.
The error of the product is at most the sum of the individual L¹ errors
because each marginal is uniform. The bound holds uniformly over the chosen level, including singular
fibres. When the weights have a common divisor the full fibre includes
all its components. Concentrating on just one component changes the
relation to one with primitive weights.

To see the second inequality, rotate a nonzero coefficient to the real
axis and integrate against the absolute cosine. Its magnitude is at most
2/π < 16/25. By Parseval and conjugate symmetry the positive half of
each sampled spectrum has squared mass at most 1/2. If every magnitude
is at most 1/2 the full cubic sum is at most 1/2. Otherwise take the
unique positive-half magnitude a above 1/2 and put b = √(1/2−a²).
The remaining half-spectrum has cubic sum at most b³. Since b ≤ 1/2,
the full sum is at most 2(a³+b³) ≤ 29/50. Apply Hölder to three factors
and the coefficient cap to the rest. The bound need not be sharp.

## A smooth interaction that crosses the threshold

Use δ = 1/(10n), g(t) = cos(t)/√(cos²(t)+δ²) and the density

    ρ(θ) = 1 + 0.9 ∏ᵢ g(θᵢ).

It is smooth and lies between 0.1 and 1.9. The half-turn flips g, so
integrating any one angle removes the entire interaction. For cosine
signs, substitution u = sin(t) in a quadrant gives

    c = 0.9 [2 arctan(1/δ)/π]^n ≥ 0.9 (1−δ)^n ≥ 0.81.

The per-angle transition sharpens with n. This is a real resource. With
fixed positive δ, this same correlation decays exponentially.

## Why timing matters

For either smooth positive density ρ above (take for example
1 + 0.9 cos L in the first class), choose the same nonzero vector ω and
set θ̇ = ω/ρ(θ). Both fields have exactly the same oriented orbits as
constant translation. The flux ρ θ̇ = ω is divergence-free, so the stated
density is invariant. Negation of all phases reverses the dynamics since
both densities are even. For rationally independent ω, long-run averages
of continuous observables equal their ρ-weighted averages. In translation
parameter s one has dt = ρ ds, and each nonconstant Fourier mode averages
to zero by direct integration. Approximation extends this to continuous
functions and then to cosine signs with null boundaries.

Thus identical paths can support different usable records through dwell
times alone. The perfect-lock singular measure is included in the exclusion
bound only. The smooth comparison uses full-support densities. These are
stationary snapshot laws. Repeated reads along one trajectory need not be
independent. The product interaction was imposed, and its spontaneous
formation and energetic cost remain open.

[Lean](PhaseParity.lean) checks the scalar cubic cap, finite tail bound and
noise conversion. The harmonic analysis and dynamics are paper arguments.
[Tests](test_phase_parity.py) check the threshold signs with integers and
sample the marginal, symmetry and integration identities.

[Sharp slope budget](PHASE_BUDGET.md) quantifies the response needed to preserve the record.
