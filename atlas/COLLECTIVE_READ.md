# One collective reading channel for countably many phases

Keep the [finite-energy rings](ENERGY_TAIL.md) and their dynamics.
Replace the local event detectors by one instrument reading the complex
sum of mode 1 across all rings. It measures two real quadratures at
each visit and uses an independent time standard.

For known 0 < d < 1, take a reading at zero and then at

    t = 2s/(6+2d²)   with s = 1, 4, 16, 64, …

**These readings uniquely determine every initial phase.** The claim
uses an infinite sequence of increasingly late measurements. One
instantaneous reading does not contain the answer.

## Mechanism

Write xⱼ = 2⁻ʲ zⱼ where |zⱼ| = 1. [CollectiveRead.lean](CollectiveRead.lean)
proves convergence of the aggregate and factors it as

    raw(t) = (1−d) exp(iπt/2) Y(s),
    Y(s) = Σⱼ xⱼ exp(iπs/4ʲ).

The first factor is known and nonzero. At s = 4ᵏ subtract Y(0).
Every faster mode has completed a whole number of turns. Mode k has
turned halfway. The slower modes have advanced by successively smaller
angles. For any absolutely summable coefficient sequence x,

    Y(4ᵏ) − Y(0) = −2xₖ + Rₖ,
    |Rₖ| ≤ (π/3) supⱼ |xⱼ|.

This follows by bounding each chord by its angle and summing π/4,
π/16, … . For the difference of two spectra with identical readings,
twice its supremum is at most π/3 times that supremum. It must vanish.
The proof works without a last mode from which to start a recursion.

## What finite observations buy

[SparseEar.lean](SparseEar.lean) proves a quantitative version. Suppose
two normalised signals differ by at most ε at zero and the first N
scheduled times, and that the differences of all coefficients j ≥ N
are bounded by B. Every coefficient difference is at most

    max(B, 2ε/(2−π/3)).

For the ring family B = 2·2⁻ᴺ suffices. A bound on phase differences
at ring j costs an extra factor 2ʲ. If both raw histories are within
η of one measured history, use ε = 2η/(1−d). The sensor becomes poorly
conditioned as d approaches 1. Exact uniqueness supplies no uniform
phase accuracy at fixed precision.

## A cancellation that delays detection

Let a = 2⁻ᵏ. Change only phases k and k+1. Use exp(±iπ/6) at k and
∓i at k+1, pairing the upper signs in one state and the lower in the
other. The two coefficient differences are ia and −ia. The initial
collective readings agree. For all real s the normalised gap is at most

    a · 3π|s|/(4·4ᵏ).

The theorem collision proves this two-tone bound. Even continuous
observation only up to |s| ≤ 4ᵏ/(3π) sees a gap at most a/4. Errors
of radius a/8 can then cover both histories via the midpoint. This is
a finite-precision obstruction for this sensor, not a lower bound
against other measurements. The example uses the same finite-energy
family and requires no change to the dynamics.

The new channel resolves a different question from the moving site
mask. Access to a calibrated sum of selected internal modes is an
extra physical assumption. It does not follow from access to the
previous site records. The model still assumes a clock.

Run `sh atlas/check-sparse-ear.sh`, `sh atlas/check-collective-read.sh`
and `sh atlas/check-tests.sh -p test_sparse_ear.py`.
