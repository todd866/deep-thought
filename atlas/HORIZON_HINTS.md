# How much is an advance hint worth?

We observe all n present cosines. Before choosing k extra continuous
real measurements, we receive b bits about which future time will be
queried. After recording, the exact time is revealed. The task is to
predict all n future cosines, with total squared error at most 0.04
for every starting phase and every allowed time.

In the family below this is possible exactly when

    2^b × k ≥ n,    0 ≤ k ≤ n.

For 1,024 oscillators and 1,024 possible times, the minimum k is

| Advance bits | Extra real readings |
| ---: | ---: |
| 0 | 1,024 |
| 1 | 512 |
| 5 | 32 |
| 10 | 1 |

The hint concerns the question alone. It carries no phase data.
The original n cosines are always supplied. The extra real readings
are exact, so the table does not equate real measurements with bits.

## One clock and many scales

Use angular frequencies ωᵢ = π/(2·8ⁱ) and times tⱼ = 8ʲ, starting at
index zero. At time j, oscillator j has moved a quarter-turn. Faster
ones have completed whole turns. For slower ones the sum of squared
sines is bounded by the geometric series

    Σ(d ≥ 1) (π/2)² 64⁻ᵈ = π²/252 < 0.04.

This bound is independent of n. The ratio of longest to shortest time
is 8^(n−1), an exponential cost. This is a mathematical construction,
with independent, noise-free oscillators and known rates.

## Why a nonlinear sensor cannot improve the count

The [shared forecast criterion](SHARED_FORECAST.md) gives one set of
at least n−k unmeasured coordinates whose squared sine weights must
fit the budget at every time in a hint group. Each requested index
has weight one at its own time. Therefore a group contains at most k
indices whenever the budget is below one. Conversely, measure the
sines for the indices in the group. The remaining cost is at most 0.04.

Thus m groups cover all horizons iff mk ≥ n. This holds throughout
the budget interval [0.04, 1). The lower bound allows overlapping
groups and arbitrary continuous combinations of all phases.

[Lean proof](HorizonHints.lean) checked by `sh atlas/check-horizon-hints.sh`.
The numerical tests enumerate coordinate choices for small populations.
Run `sh atlas/check-tests.sh -p test_horizon_hints.py`.
