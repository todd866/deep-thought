# An early backup can be exact and arbitrarily fragile

The [one-spare theorem](ONE_SPARE.md) lets a single measurement taken
before the main schedule repair any one known omission, in exact
arithmetic. How much of a late measurement can an early one reveal?

Let pₘ(s) be the response to a unit change at slot m, with zero
change at every other scheduled slot. The repair gain is |pₘ(s)|.
If the missing value changes by c, the spare changes by c pₘ(s).

**For any bounded observation window, even the best possible gain
tends to zero as the missing slot moves later.** The observer can
choose a different time for each gap. This still holds if all the
other scheduled readings are exact and available forever.

## The budget

[RepairBudget.lean](RepairBudget.lean) proves two bounds for every
finite set F of missing indices, considered one at a time.

    Σₘ∈F |pₘ(s)|    ≤ 40π |s| / 3
    Σₘ∈F |pₘ(sₘ)|   ≤ 20 (2L + 4π/3)     if |sₘ| ≤ 4ᴸ, L ≥ 0 integer.

For example, to give each of N slots gain at least g, the second
inequality requires L ≥ Ng/40 − 2π/3. The available time horizon
4ᴸ must eventually grow exponentially in N for fixed positive g.
The constants are upper estimates. No exponential decay rate for
individual slots is claimed.

The key is to combine the impulse responses with freely chosen signs.
Their scheduled samples have magnitude at most one, and every impulse
vanishes at zero by the finite-spectrum baseline identity. The
[real readout bound](REAL_READ.md) limits each coefficient of such
a signed sum to 10 in magnitude. Choose signs separately to maximise
the real and imaginary parts of a given coefficient. The sum of the
magnitudes of that coefficient over all selected impulses is at most
20. In the first L modes a phase chord is at most 2. In the rest
it is bounded by a geometric series with sum 4π/3. This yields the
second inequality even for slot-dependent probe times.

## What this means for a sensor

[WeakSpare.lean](WeakSpare.lean) verifies the following statement for
the original fixed-amplitude oscillator family with an unknown constant
offset. For any ε > 0 and fixed window, every sufficiently late index
admits two distinct phase configurations whose readings agree at every
other scheduled index. At the missing index they differ by c > 0.
Everywhere in the window their readings differ by less than εc.

Even if an instrument sampled the entire window, pointwise adversarial
errors of radius εc/2 would allow the midpoint record to fit both
possibilities. Thus there is no uniform Lipschitz bound for recovering
the lost value from early data in the supremum norm. The allowed c
can shrink with m. This does not imply a fixed absolute error floor or
an impossibility result for independent random noise.

Run `sh atlas/check-repair-budget.sh`, `sh atlas/check-weak-spare.sh`
and `sh atlas/check-tests.sh -p test_repair_budget.py`.
