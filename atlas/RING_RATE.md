# One drift rate from relative tracking

[RingRate.lean](RingRate.lean) continues the [spatial criterion](RING_CRITERION.md). Let E(t,i) be the unwrapped tracking error at site i, equal to t times the initial value xᵢ minus the actual angle. Assume the difference between errors at any two sites at the same tick is bounded by B, uniformly in time.

## A single rate governs space and time

There is a unique real c for which E(t,i) stays within bounded distance of tc across all sites and ticks. The original B suffices even for intervals beginning at an arbitrary tick s.

    |E(s+t,i) − E(s,i) − tc| ≤ B
    |sum of Ax over any m consecutive sites − mc| ≤ B

A is the initial neighbour average. Consequently a temporal estimate at any site and a spatial estimate anywhere in the chain differ by at most B/t + B/m for positive durations and lengths. The estimates require access to tracking error and averaged input respectively. The existence of a common rate does not imply equal rotor speeds. Each actual angle tracks t(xᵢ − c) to within B.

## Why the bound survives translation

The recurrence E(t+1) = Ax + A E(t) implies that an interval of length t starting later has an error increment between the original lower and upper bounds for E(t) across sites. Repeating intervals of two different lengths to a common multiple makes their allowable rates overlap. Taking the supremum of all lower rates gives c. Two distinct rates would separate linearly and eventually violate any finite error budget. Subtracting c from the input of any translated chain gives the spatial estimate by the previous necessity theorem.

## When the error can count forward

The rate is positive exactly when some finite horizon guarantees at least one unit of error increase at every site over every interval at least that long. For c > 0, any integer horizon above (B+1)/c works. Short intervals can still run backwards. For example, repeat the word (−1,0,1,1). Its first adjacent average is −1/2 and its mean is 1/4. Periodicity gives bounded equal-length discrepancies, and the spatial estimate over arbitrarily many full periods forces the rate to equal the mean.

The counter here is a derived tracking error. The system already has synchronous ticks. This result does not derive physical time or establish a mechanism for reading that counter without a reference.

## Verification

Run `sh atlas/check-ring-rate.sh` for the Lean axiom audit. Run `python3 -B atlas/check_ring_rate.py` for 799,995 exact interval checks on all ternary periodic words of lengths one through six. Of these words, 216 have positive mean and a negative first increment somewhere.
