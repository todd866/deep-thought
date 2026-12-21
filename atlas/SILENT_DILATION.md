# How many directions can hide exact decay?

Take a real inner product space, a fixed invertible linear isometry U and a unit vector x. The sensor measures overlap with the starting direction. Suppose

    ⟨x, U^k x⟩ = a^k    for k = 0,…,N,    |a| < 1.

**The minimum dimension is exactly N + 1.** The dynamics preserve all distances. In dimension d the overlap must depart from this law by step d at the latest. This is a finite-horizon instance of orthogonal dilation theory.

## Why each additional step needs a direction

Write vᵢ = Uⁱx. Isometry fixes every pairwise overlap from the single observed sequence. Subtract the predicted part of each new vector to obtain

    r₀ = x
    rᵢ₊₁ = vᵢ₊₁ − a vᵢ.

Each new residual is orthogonal to all preceding vectors and has squared length 1 − a². Thus the N + 1 residuals are linearly independent. This is a constraint on the space needed from the outset. No physical dimension needs to appear during a run.

## Why the bound is sharp

Start with N + 1 orthonormal vectors eᵢ. Set v₀ = e₀ and vᵢ₊₁ = a vᵢ + √(1 − a²) eᵢ₊₁. The pairwise overlaps have precisely the required form. The Lean proof builds a single U by successive reflections. At each stage the new reflection corrects the next image and fixes all previously matched images. No external sequence of controls is needed during execution.

## Comparison with the archive

For a = 1/20, a hundred exact decay steps cost 101 dimensions in this model. The [rigidity theorem](SILENT_RIGIDITY.md) instead keeps the entire base update fixed for every momentum. Here only one scalar trace on a chosen orbit must agree. The extra directions can feed back later. This reproduces a decay law, not the full tape computation.

There is no general dimension bound here for noisy measurements, arbitrary sensors or nonlinear updates. Exact equality matters, especially once the signal is below the resolution of an instrument.

[Lean source](SilentDilation.lean) includes the lower bound, finite-dimensional obstruction and matching orbit. Run `atlas/check-silent-dilation.sh` for all 12 checks and the axiom audit.
