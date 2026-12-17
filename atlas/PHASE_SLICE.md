# Smooth waves, folded measurements and fluid concentration

## A fold that survives infinitely many modes

Take a phase circle and an arbitrary square-summable sequence h of
additional mode amplitudes. Represent a configuration by

    (h, (2^(1−n) cos(nθ), 2^(1−n) sin(nθ)) for n ≥ 1).

The exponential decay permits differentiation of every order in the
Hilbert norm. The first pair recovers the phase, and its tangent has
unit length. The full embedding is regular. No phase is designated first.

Keep h and only the first cosine. Near θ = 0 the measured coordinate is
1 − x² for x = √2 sin(θ/2), an exact fold. Opposite phases agree.
The inverse slope diverges as the two branches meet. If θ is uniform,
the recorded density is 1/(π√(1−y²)) for −1 < y < 1 by change of
variables. The density diverges while every recorded value stays finite.
Adding ε sin θ with ε ≠ 0 distinguishes the branches and gives a tangent
norm at least min(1,|ε|). This makes the measurement choice testable.

A fold here is loss of local invertibility under projection. In general
relativity a common singularity criterion is an inextendible geodesic of
finite affine length, which requires a spacetime metric and a domain.
See [Singularities and Black Holes](https://plato.stanford.edu/entries/spacetime-singularities/).
No such criterion is decided by this example.

## One phase and infinitely many possible waveforms

Let U(x,θ) be a smooth spatially compact vector field on ℝ³ times a
circle of circumference one. θ labels compatible phases, with no
speed, origin or chronological direction. Suppose the joint H¹ norm
is at most B. This bounds the L² norms of the field and its first
spatial and phase derivatives. A record reads u(x) = U(x,σ(x)) for
any measurable selector σ, including one chosen to maximise speed.

At each x, the supremum of |U|³ is at most its phase average plus
the integral of 3|U|²|∂θU| by the fundamental theorem of calculus.
Integrating in x and applying Cauchy–Schwarz gives

    ‖u‖₃³ ≤ ∫ supθ |U|³ dx
           ≤ (‖U‖₂ + 3‖∂θU‖₂) ‖U‖₄² ≤ 4 C² B³.

For the last step extend periodically and multiply by a fixed smooth
cutoff equal to one on one period. Apply the [four-dimensional Sobolev
inequality](https://n.ethz.ch/~adinis/CalcVar.pdf#page=14) to this extension.
The joint budget assumes a phase metric, not an elapsed time.
The argument also allows a distribution of readout phases at each x
by convexity. Selecting phases need not preserve divergence freedom.

## Limits of the protection

Take a nonzero smooth compact divergence-free spatial bump φ and
a smooth even phase bump ψ supported inside a coordinate chart with
ψ(0) = 1. For m phase coordinates use

    Uλ(x,θ) = λ^((1+m)/2) φ(λx) ψ(λθ),     λ ≥ 1.

The squared joint mass scales as λ⁻² and the squared first derivative
norms stay constant. For m = 1 the recorded peak diverges, and the
fixed phase-zero Lᵖ norm grows as λ^(1−3/p) for p > 3. For m = 2
even the L³ norm grows as √λ with bounded recorded L² norm.
Both examples are invariant under phase reversal. These are separate
configurations, with no evolution asserted.

[PhaseSlice.lean](PhaseSlice.lean) checks a finite variation estimate,
arbitrary sitewise selection, the final scalar budget step and separation
by a second channel in the fold normal form. The continuum proofs are
on paper. The bound is conditional on the joint budget and supplies
neither a fluid equation nor a derivation of a spacetime metric.
