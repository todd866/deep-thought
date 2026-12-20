# A quiet twist with a finite unwinding barrier

Place N ≥ 3 phases on a ring. Start with each directed neighbour difference equal to 1/N turns. The phases make one full turn around the ring. Finish with every oscillator aligned. Allow continuous paths with fixed links and well-defined phases. Score a configuration by the sum of squared shortest neighbour differences, measured in turns.

| Quantity | Formula | N = 100 |
|---|---:|---:|
| Initial score | 1/N | 0.010000 |
| Lowest possible peak | N / (4(N−1)) | 0.252525 |
| Increase required above the start | (N−2)² / (4N(N−1)) | 0.242525 |

The initial score vanishes as the ring grows. The peak tends to 1/4. This comparison keeps the coefficient of every link fixed. Dividing the score by N as in the [unwrapped comparison](CONTINUOUS_RING.md) makes both values vanish. Their ratio still grows as N/4.

## Why a local slip forces a collective response

Use continuous real lifts of the edge differences whose sum remains one. Reducing each modulo one closes the ring. The lifted values can be reconstructed as positions around the circle by taking cumulative sums modulo one. At alignment every lifted difference is an integer. At least one therefore ends at one or higher. It must cross half a turn.

At that crossing the selected link contributes at least 1/4. The other N−1 links have signed differences summing to a half-integer, irrespective of which integer wraps are subtracted. Their squared sum is at least 1/(4(N−1)) by Cauchy–Schwarz. The excess above the optimal peak bounds the sum of squared deviations of those other differences from their mean. At equality they all agree, each with magnitude 1/(2(N−1)) turns. This constrains any path attaining the minimum.

## A path that attains the bound

For path parameter t from zero to one, give N−1 links the difference (1−t)/N. Give the remaining link the balance needed for the sum to stay one. Its shortest signed difference changes branch at t = (N−2)/(2(N−1)). The score reaches the bound there and never exceeds it. The path can be reversed.

[Lean](WindingBarrier.lean) proves the minimum over continuous lifted paths. The lower bound covers every choice of integer wraps at the crossing and the upper bound supplies a choice at every point of the explicit path. [Exact tests](test_winding_barrier.py) check rings of size 3 through 16 and small grids of crossing configurations. Run sh atlas/check-winding-barrier.sh and python3 -B -m unittest atlas.test_winding_barrier.

The calculation gives an energy barrier if the interaction energy is proportional to this score. It does not determine a lifetime, a switching rate, heat released, or spontaneous formation of the twist. A link that can disconnect or a mode whose amplitude can vanish may open another path.
