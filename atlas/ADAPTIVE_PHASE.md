# One measured phase combination among arbitrarily many

Consider a smooth field U on ℝ³ times m unit phase circles, compactly
supported in space. A measurement averages U over phases. At each
location the observer may choose a different probability measure from
a family F, even after seeing U. The strongest possible reading is

    M U(x) = sup_{μ ∈ F} |∫ U(x,θ) dμ(θ)|.

The same estimate holds for Euclidean vector fields. The supremum is
measurable since each candidate is continuous in x.

## Exact adaptive test

The bound ‖M U‖₃ ≤ C ‖U‖_{H¹} holds exactly when there is one K with

    Σ_{|n| ≤ R} |μ̂(n)|² ≤ K R     for every μ ∈ F and every R ≥ 1.

Necessity follows by testing every fixed member with the same constant
in the [packet argument](FOLD_READOUT.md). The fixed-measure Fourier
proof in x does not directly handle spatial switching. Instead split
the phase frequencies separately at each x. Put

    A² = Σ |Û(x,n)|²,     B² = Σ (1+|n|²)|Û(x,n)|².

Here the hat transforms only phase. If A vanishes the reading vanishes.
Otherwise split at R = B/A ≥ 1. By Cauchy–Schwarz the low part has norm
at most √(KR) A. On r < |n| ≤ 2r the sum of |μ̂(n)|²/|n|² is at most
2K/r. Summing from r = R by doubling gives at most 4K/R, so the high
part has norm at most √(4K/R) B. Together these give

    (M U)² ≤ 9 K A B,
    ‖M U‖₃² ≤ 9 K ‖A‖₆ ‖B‖₂ ≤ 9 K C₃ ‖∇ₓU‖₂ ‖U‖_{L²ₓ H¹θ}.

The last step uses [spatial Sobolev in dimension three](https://n.ethz.ch/~adinis/CalcVar.pdf#page=14)
and |∇A| ≤ ‖∇ₓU(x,·)‖₂ by the norm inequality. Parseval uses normalised
phase measure. C₃ is independent of m. No derivative of a measurement
choice is required. This controls amplitude in L³ only. A switch between
two phases can introduce a spatial jump even for a smooth U.

## One lock versus two

Fix any nonzero integer vector k and phase b. Average uniformly on the
whole fibre k·θ = b modulo one, using translated Haar probability.
For a nonprimitive k include every component. A character integrates
to zero unless its index is a multiple of k: translating within the
kernel leaves the integral unchanged, and characters trivial there
factor through the quotient circle. On the surviving line its magnitude
is one. Thus at most 2⌊R/|k|⌋+1 ≤ 3R indices contribute.

One can choose both k and b at every point, including to maximise the
reading, without changing K = 3. For example selecting any one relative
phase θᵢ−θⱼ works when all remaining freedom is averaged uniformly.
The estimate is uniform over increasing finite oscillator banks. It
also applies to cylinder fields on countably many circles with finitely
supported k: include the active coordinates and those in k, or note
that a nonzero coefficient on an unused phase gives the full average.
This makes no assertion about pointwise representatives of arbitrary
infinite-dimensional fields.

Fixing θ₁ and θ₂ instead retains a full two-dimensional lattice.
Already at R = 2n the square of (2n+1)² modes violates every linear
bound as n grows. Even a fixed readout of this type fails. Counting
the number of displayed outputs would miss this distinction. Both
devices can display just one scalar.

The assumptions concern the joint variation budget and uniform
averaging over unresolved phases. A locked physical oscillator need
not realise that measure. Neither a temporal arrow, a fluid equation
nor the dimensionality of spacetime follows from the estimate.

[AdaptivePhase.lean](AdaptivePhase.lean) checks six steps in the
shell, summation, Cauchy–Schwarz, balancing and counting arguments.
The analytic and character arguments are on paper.
