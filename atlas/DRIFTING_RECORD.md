# When drift reveals a hidden coordinate

In [Workshop at 863c89e](https://github.com/todd866/workshop-private/tree/863c89e80c090a147878ef5297972cb9ade730cd/lean/dimensional-unification/DimensionalUnification/Hangs), StandIn separates configuration readings from phase queries. PartialDimensionAndBraids varies a fourth weight. TransientDimensionAndPatches bounds the time for accumulated phase to cross a threshold. Here we ask what information survives at that crossing.

## A record with three channels

Keep four real amplitudes fixed in a rotating frame. Rotate the last pair reversibly and retain three coordinates

    R(a) = (x, y, z cos a + w sin a).

The omitted coordinate is −z sin a + w cos a. We assume calibrated phases and a common underlying state across readings. Arbitrary changes between samples invalidate the inverse. The record has three scalar channels of ideal precision. This model assumes neither finite bit capacity nor a physical dimension for any particle.

Two readings determine the four amplitudes exactly iff sin(b−a) ≠ 0, the determinant of the last two equations. With the first phase zero and positive drift δ, the third channel reads z initially, w at π/(2δ), and −z at π/δ. Sampling every half-turn can miss w forever. A retained quarter-turn reading still works when the instantaneous view becomes blind again.

If only the second reading has additive error e, the recovered w has absolute error |e|/|sin b|. A tiny drift can therefore yield mathematical uniqueness and poor experimental resolution simultaneously.

## A fractional measure derived from the readout

For nonnegative weights summing to one, form G = Σ pᵢ RᵢᵀRᵢ. Its first two diagonal entries are one and its remaining two-by-two block has trace one. Expanding that block gives

    D = (tr G)² / tr(G²) = 18 / (5 + |Σ pᵢ exp(2i aᵢ)|²).

The Lean proof uses real sine and cosine sums. D ranges from 3 to 3.6. Two equally weighted observations at 0 and b give D = 18/(5 + cos² b), with D > 3 exactly when the pair determines the state. At a quarter-turn the weights are 1, 1, ½, ½. All four directions are recoverable even though sensitivity is uneven. Workshop's added-channel model can reach four because it supplies extra weight. Here one channel shares its sensitivity between two directions.

## What primes contribute

Relative to log 6, log 12 drifts at log 2. Both lie in the rational span of log 2 and log 3. Even arbitrarily slow drift is possible within that span by taking ω = log 6 + log 2/n for positive integers n. Lean proves the integer relation and positive detuning for each n. Conversely, the composite 14 introduces log 7 relative to the basis 2, 3, 5 by unique factorisation.

To test a prime-specific effect, control the sampled phase differences. Rescaling sampling intervals inversely with frequency makes the log 6 and log 14 examples agree. A physical theory would have to explain how the frequencies select couplings, sampling times or noise levels. This model takes those as inputs.

## Reproduction

Run `atlas/check-drifting-record.sh` for the 18 Lean declarations and axiom audit, and `python3 -B atlas/test_drifting_record.py` for five numerical checks. Gemini drafted the numerical checks, which were reviewed and extended with dependent drift and noise.
