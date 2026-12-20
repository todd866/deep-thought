# Which way does a phase difference point?

Let x be a stable population of N ≥ 1 complex amplitudes. The detectors read magnitudes. Unknown common phase is unavoidable here because multiplying all entries by the same unit complex number leaves every measurement below unchanged.

## A missing orientation

The pairs (1,i) and (1,−i) give exactly the same magnitude for every real linear mixture, since |a+bi| = |a−bi|. Even after allowing independent global rotations of the two candidates, any single reconstruction incurs complex coordinate error at least 1/√2 for one of them. A quarter-turn before mixing changes the picture. The reading |x₁−i x₂| gives 2 for one pair and 0 for the other.

This assumes a calibrated direction for the quarter-turn. It supplies a relative phase convention, without selecting an absolute phase origin. The example concerns instantaneous mixtures. A time series with known dynamics can supply additional information.

## Recovery with two mixtures per additional component

1. Read mᵢ within ε of |xᵢ| and choose any index h with maximal report r = mₕ.
2. For each other i, measure pᵢ ≈ |xₕ+xᵢ| and qᵢ ≈ |xₕ−i xᵢ|. Each absolute error is bounded by ε. Here the multiplier i denotes the imaginary unit.
3. Return r for the reference. If r ≤ 7ε, return zero for the other entries. Otherwise, use the following real and imaginary parts.

       Re = (pᵢ² − r² − mᵢ²)/(2r)
       Im = (qᵢ² − r² − mᵢ²)/(2r)

The first mixture measures the in-phase projection and the second measures the perpendicular projection. In a frame where the reference equals A ≥ 0, the exact squared readings are A² + |z|² + 2A Re(z) and A² + |z|² + 2A Im(z).

For N components this takes 3N−2 scalar readings in two rounds. Up to a single common rotation, every complex coordinate error is at most 8ε. In the weak-reference branch each amplitude is at most r+ε. Otherwise each recovered Cartesian component is within 79ε/14, so their combined error is below 8ε for ε positive. The constants are sufficient bounds. The proof gives no uniform guarantee on the angle of a near-zero amplitude.

The bound assumes the same underlying state across both rounds, calibrated unnormalised sums and bounded additive error on magnitudes. A normalised physical mixer changes the error units. The result does not derive a physical source of phase orientation or an arrow of time.

[Lean](ComplexMix.lean) checks the recovery estimate, common rotation symmetry, indistinguishable real mixtures, error obstruction and quarter-turn witness. [Numerical tests](test_complex_mix.py) exercise 5,760 combinations of amplitudes, rotations and endpoint errors plus 441 real mixtures. Run `sh atlas/check-complex-mix.sh` and `python3 -B -m unittest atlas.test_complex_mix atlas.test_adaptive_mix atlas.test_band_fold`.
