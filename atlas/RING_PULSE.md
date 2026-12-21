# When local samples produce a shared count

[RingPulse.lean](RingPulse.lean) connects the [common drift theorem](RING_RATE.md) to a local record of completed events. Each site begins with zero carry and zero count. It adds the new visible sample to the carry. If the sum reaches one, it emits a pulse, increments the count and subtracts one. Otherwise it emits zero. At most one pulse is written per update, even on a large overshoot. Negative samples can reduce the carry below zero.

The decision needs only the latest sample and a signed real carry. It never consults the tick index, the count, a neighbour, the initial profile or the drift rate. The underlying chain still supplies synchronous updates. Exact real storage is an idealisation.

## Guarantees

The accumulated signal E equals count plus carry. Assume E stays within B of ct across sites and times, as follows from the previous shared theorem under uniformly bounded relative error. Put r = max(0, min(1,c)). For every site and tick,

    rt − B − 1 < count ≤ rt + B.

A positive c is necessary and sufficient for a finite horizon within which every site writes at least once from every starting tick. The carry stays bounded at each site exactly when 0 ≤ c ≤ 1. Within this range its absolute value is at most 2B+1. Bounded magnitude does not imply finite precision. Above capacity the count approaches one event per update while the carry grows without bound.

If simultaneous E values differ by at most B across the chain, the counts differ by strictly less than B+1. For B below one, no two counters ever differ by more than one event. This allows the pulses to occur at different updates.

## What the count forgets

Two finite initial profiles (0,2,−8,26) and (0,0,0,8), extended by zeros, produce the following exact site-zero histories.

| Local samples | Pulses | Final count | Final carry |
|---|---|---:|---:|
| 1, −1, 1 | 1, 0, 0 | 1 | 0 |
| 0, 0, 1 | 0, 0, 1 | 1 | 0 |

The final sample is identical. Even with that sample and the entire final meter state, the preceding meter state is ambiguous. Retaining the last pulse bit makes the update invertible given its input. This is a worst-case one-step distinction at the meter. It implies neither one bit of entropy each tick nor irreversibility of the entire chain.

## Verification

Run `sh atlas/check-ring-pulse.sh` for Lean and the axiom audit. Run `python3 -B atlas/check_ring_pulse.py` for 305,856 exact site checks over signed periodic inputs of periods one through five, including negative and above-capacity rates.
