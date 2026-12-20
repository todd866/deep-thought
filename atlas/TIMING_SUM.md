# One sensor preserves the topology of the timing code

Add the [weighted angular residuals](TIMING_NOISE.md) before measuring.
At the midpoint each bit contributes either +pₖ or −pₖ, where
pₖ = 2^(-K−2k−5). The scalar sum is a closed topological embedding of
infinite binary sequences with their product topology into the real line.
In particular, convergence of readouts is equivalent to eventual agreement
on each fixed finite prefix.

This is a Cantor set of possible readings. The code uses infinitely many
oscillators, but the binary sequence space itself has topological dimension
zero. The result concerns these specially chosen paths and an ideal sum
with known gains. It gives no general compression of continuous phase space.

## Exact price of combining the channels

To guarantee bits 0 through k under uniform absolute error r, the thresholds
in the same weighted turns are

| Readout | Necessary and sufficient |
| --- | --- |
| Separate modes | r < pₖ |
| Single sum | r < 2pₖ/3 |

After subtracting the known earlier bits, all later bits together can
contribute at most pₖ/3. The sign therefore decodes the next bit below
the stated threshold. At equality, one positive bit followed by all
negatives and one negative bit followed by all positives can produce
the same noisy reading. Both sequences can share any chosen earlier prefix.

The entire sum follows the same tent shape scaled by its midpoint value.
An error with that same shape preserves the ambiguity throughout the trip.
The noise bound here applies **after** summing. Errors accumulated separately
before summation, independent repeated measurements and unknown gains
are different sensor models.

[Lean](TimingSum.lean) proves convergence, the closed embedding, recovery,
sharp boundary examples and the full-history threshold. Run
`sh atlas/check-timing-sum.sh` and `python3 -B -m unittest atlas.test_timing_sum`.
The tests also check finite truncations, whose smaller tails leave larger gaps.
