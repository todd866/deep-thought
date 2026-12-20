# What a local read costs

The [reversible access model](MOMENT_ACCESS.md) allows a direct swap between
any two modes. Replace that assumption with exchanges of adjacent amplitudes
in frequency-index order. Take one zeroth-moment reading after processing,
with unknown additive error of magnitude strictly below 23/24.

[Lean](MomentRoute.lean) gives the following bounds for an unknown ±1
amplitude at zero-based index k.

| Prior information | Necessary depth | Sufficient depth |
| --- | ---: | ---: |
| Other amplitudes anywhere in [−1,1] | k | k |
| First d moments known to be zero, k ≥ d ≥ 1 | k − d | k |

At index 100 with four exact zero moments, at least 96 layers are necessary
and 100 suffice. There is no bound here on the optimal cost of restoration.
Our construction uses another 100 exchanges to restore the full state.

## Why the delay survives global sensing

The route swaps k with k−1, then k−1 with k−2, down to the front. The
sign read retains the same margin for every k. Reversing the sequence
undoes every exchange, assuming a nondisturbing observation.

The lower bound allows arbitrary bounded-output transformations where
output j depends only on inputs through j+t at depth t. This includes
parallel nearest-neighbour layers, even nonlinear ones. If the inputs
agree through t, the front amplitudes agree. Although the sensor sees
the entire bank, each reading differs from that common front amplitude
by at most 1/24. Allowed noise can therefore give both states the same
reading, defeating any decoder.

Without prior constraints, change just bit k. For the zero record,
the moment freedom criterion gives an arbitrary tail starting at d.
Prepending t+1 zeros multiplies each moment by a fixed factor, preserving
zero. This produces opposite signs at any k ≥ d+t+1 while the first
t+1 amplitudes agree. This argument need not work for nonzero records.

The result counts layers in a specified control model. It assumes
addressable exchanges, with no physical mechanism or duration assigned
to them. It does not cover adaptive sequences of intermediate readings.

Run `sh atlas/check-moment-route.sh` from the repository root.
