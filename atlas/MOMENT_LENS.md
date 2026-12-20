# An arbitrarily small sensor change restores exact observability

Use the same infinite [autonomous chain](MOMENT_CASCADE.md) with a zero
boundary source and initial amplitudes in [−1,1]. Measure a weighted sum
of the current state. Keep the weights through any index L and reduce
every later weight.

| Sensor | Weight at index j | Information in the exact time trace |
| --- | --- | --- |
| Geometric | 25⁻ʲ | One weighted sum of the initial state |
| Modified | 25 raised to −j − max(j−L,0)² | The entire initial state |

The [geometric sensor](MOMENT_TRACE.md) misses infinitely many independent
choices even if it runs forever. For the modified sensor, [Lean](MomentLens.lean)
proves that equality of readings for every time in (0,T), for any T > 0,
forces equality of the initial states.

The readings differ by at most (25/12) 25⁻⁽ᴸ⁺¹⁾ uniformly over all allowed
starts and all nonnegative times. With L = 8 this is below 5.47 × 10⁻¹³.

## How weaker weights reveal more

The derivative of the reading plus the reading itself gives a new sum
with every weight shifted by one index. Repetition exposes all shifts.
Geometric weights only reproduce scaled copies of the same sum.

For the modified weights, successive shifts concentrate the relative
weight on the first coordinate where two states differ. After dividing
by that coordinate's weight, the contribution of all later coordinates
tends to zero. Equal traces therefore force equality site by site at an
interior time. The exact inverse flow recovers the initial state.

## Where finite precision matters

Choose a nonzero [silent trajectory](MOMENT_TRACE.md) for the original
sensor. For any positive error allowance, we can choose L large enough
that the modified sensor can report zero throughout the same trajectory
within that allowance. Its exact output still distinguishes the trajectory
from the stationary zero state on every positive window.

This is an injectivity theorem. It assumes a continuum of exact readings.
Taking repeated derivatives and dividing by vanishing weights can magnify
measurement errors. No stable reconstruction algorithm follows.

Run `sh atlas/check-moment-lens.sh` from the repository root.
