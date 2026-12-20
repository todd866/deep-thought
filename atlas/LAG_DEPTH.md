# Arbitrary suppression depth at fixed input dimension

For a history u of length k > 0, replace u by its sign reversal followed by u, preserving temporal order within each copy. Repeat n times. Length grows to 2ⁿk while peak input amplitude stays fixed.

For the lag update x ← rx + input starting at zero, the final response is the original response multiplied by

    G = ∏_{j=0}^{n−1} (1 − r^(2^j k)).

[Lean](LagDepth.lean) checks the length, factorization, positivity for 0 ≤ r < 1, equivalence of output equality for equal-length inputs, and upper bound G ≤ kⁿ 2^(n(n−1)/2) (1−r)ⁿ. Run `sh atlas/check-lag-depth.sh`.

Each factor is (1−r) times a geometric sum approaching 2^j k at unity. Thus the multiplier has exactly n zeros counted with multiplicity there. The original response can contribute additional zeros. Across the full response curve the k independent polynomial coefficients remain identifiable by division for r < 1 and polynomial uniqueness. This last argument is on paper. A single probe retains any pre-existing collisions.

For four independent signs and four doublings the resulting 64 inputs give 16 distinct exact readings at r = 0.999, all within 6.4 × 10⁻⁸ of zero. An instrument with that absolute error allowance could report zero for every history. At r = 1 every reading is exactly zero. The example was checked by direct rational enumeration.

The number of hidden parameters and the order of suppression can be varied independently. History length pays for the extra cancellation. This is a constructed linear filter example.
