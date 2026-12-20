# Choosing a reference before measuring magnitudes

The [two-peak example](BAND_FOLD.md) makes relative sign exponentially difficult to read from a passive magnitude curve. What changes if signed real amplitudes are available for controlled mixing before their signs are lost?

## Two rounds

For N stable real amplitudes, measure mᵢ within ε of |xᵢ|. Pick any index h with maximal reported magnitude. For every other i measure sᵢ within ε of |xₕ+xᵢ|.

Return mₕ at the reference and sᵢ−mₕ−ε elsewhere. These 2N−1 readings recover every coordinate within 3ε after a single global sign choice. The estimate is dimension independent and permits zeros, adversarial noise and ties. This is an absolute error bound, so tiny entries can still have the wrong sign.

Orient the reference to A ≥ 0. An oriented entry x could be more negative than −A since the maximum was chosen under noise. But |x| ≤ mₕ+ε and A ≥ mₕ−ε. Those inequalities limit the folding error. Subtracting ε in the decoder centres the worst-case errors on either side of the fold.

**Sharpness.** In units of ε, take (2,2,4) and (2,−4,4). Both permit reports (3,3,3). With the first entry as reference, both permit pair reports (3,5). The second coordinates differ by 6. Reversing one entire vector gives a difference of 8 in the third coordinate. Every decoder must err by at least 3 on one input, even allowing a global sign choice. Relabel the example for any deterministic choice on the tie. This lower bound concerns the specified sum measurements.

## Why feedback matters

A fixed layout restricted to magnitudes of single entries and weighted pairs must include every unordered pair for exact recovery on arbitrary sparse inputs. If i and j never mix, leave all other entries at zero and change just one of the two signs. The resulting records agree. Thus a fixed pair layout needs at least N(N−1)/2 pair readings, while choosing the reference after the first round needs N−1 pairs. For 100 components that is at least 4,950 fixed pairs versus 100 initial and 99 adaptive readings. This argument does not cover dense linear mixtures.

## Reversible implementation and its cost

The signed map (a,b) ↦ ((a+b)/√2,(a−b)/√2) preserves the sum of squares and is its own inverse. If the first output's magnitude is measured within ε, multiply that reading by √2 before decoding. The error guarantee becomes (2+√2)ε. The signed mixer is reversible. Reading only a magnitude still discards information.

For the two peaks, the signed endpoint values are the coefficients themselves. The extra sum reading requires their coherent combination before detection. It cannot be reconstructed by adding two recorded magnitudes. A physical implementation must preserve access to the reference across the probes, or replay the same state. The bound counts scalar readings and does not quantify the cost of preparing, routing or retaining signals. It concerns real signs, not arbitrary complex phases.

[Lean source](AdaptiveMix.lean) · [Integer tests](test_adaptive_mix.py). Run `sh atlas/check-adaptive-mix.sh` and `python3 -B -m unittest atlas.test_adaptive_mix atlas.test_band_fold`.
