# The cost of keeping one bit

The [controller result](MOMENT_CONTROL.md) held an entire bank fixed.
Here all microscopic coordinates may keep changing. A single signed reading
must start at or below −r and remain at or above r for samples 1 through N.
A unit-sensitive sensor changes by at most the distance between states.
For r > 0 any absolute readout error strictly below r preserves the sign.

## A geometric test

Write xᵢ for the complete state. Such a sensor exists exactly when every
later sample lies at least 2r from x₀. Necessity follows from sensitivity.
The sensor d(x₀, x) − r suffices, even over an infinite horizon. It may
require access to the whole state and a reference to the initial point.

Suppose rewinding i steps amplifies distances by at most L > 0, uniformly
in i. Only the following comparisons along this trajectory are needed.

    d(x₀,xₖ) ≤ L d(xᵢ,xᵢ₊ₖ)

Then every pair among the N+1 states is separated by at least 2r/L.
A coding of the full state into cells of diameter strictly below 2r/L
therefore needs at least N+1 codes. The N positive samples alone need N.
This is a resolution requirement for the full trajectory, even though the
sign recorder only uses two symbols. The samples need not be independent.

On a compact metric space a finite cover by open balls of radius r/L
exists, so permanent writing at positive margin is impossible under this
uniform bound. Distance-preserving dynamics have L = 1. The argument
covers samples of a continuous flow taken at a fixed interval.

## Reversibility alone leaves another possibility

On [0,1], iterate x ↦ x² from 1/2. The continuous inverse is the square root.
The reading 3/8 − x starts at −1/8 and then stays at least +1/8. This margin
is optimal because the first step moves only 1/4. The state continues to
change according to xᵢ = 2^(−2^i).

How sensitive is reversal? Restoring the original separation of the first
two samples from the pair at i and i+1 requires an amplification factor
of at least 2^(2^i)/4. At i = 8 this is 2^254. Distinguishing that pair
requires absolute resolution on the scale of 2^(−256) or finer, even as
the sign remains easy to read. This is a bound on distance amplification,
not a runtime, heat or energy law. The interval map is invertible but
does not preserve length.

[MomentRecord.lean](MomentRecord.lean) proves the sensor criterion, packing
bound, compact obstruction, interval homeomorphism, sharp margin and
inverse amplification estimate. Run `sh atlas/check-moment-record.sh`.
