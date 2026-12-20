# A common disturbance lets one count replace many switch labels

Repeat the [hidden-switch experiment](PHASE_HIDDEN.md) with the switch set
to sum exactly when the observed first report plus a comparator offset
is nonnegative. Each group shares a single unknown offset. The decoder
gets all individual reports and knows group membership.

For group sizes n₁, …, nₘ, the exact minimum number of extra fixed-length
bits for guaranteed recovery is the least k satisfying

    2^k ≥ (n₁+1) × … × (nₘ+1).

The report error bound r and comparator offset bound s are both positive,
with r < 1/2 and r+s < 1. Errors are worst case. The counts are stored
without error. The result concerns this fixed zero-threshold switch.

| 100 switches, r = 0.2 and s = 0.4 | Extra bits |
| --- | ---: |
| One shared offset | 7 |
| Ten independent groups of ten | 35 |
| One independent offset per switch | 100 |

## Why this is exact

As the common offset increases, switches enter the sum branch in order
of decreasing first report. Tied switches enter together. The count of
sum choices therefore determines all choices given the reports. Encode
the tuple of group counts jointly to avoid rounding each group up to
a whole number of bits.

For the converse, give the n switches distinct first reports −iδ for
i = 1,…,n, with δ = min(r,s)/(n+1). Let the drift be jδ for j = 0,…,n.
Exactly the first j switches choose sum. At each position choose the
middle input that returns zero through its selected channel. All n+1
input banks have identical reports. Independent groups multiply the
number of possibilities, even for an encoder given the true inputs.

## The saving is fragile

Even an arbitrarily small positive amount of independent comparator
jitter restores the n-bit lower bound in the worst case. Set every
first report and the shared drift to zero. Each switch can go either
way, and the two middle inputs can both produce a second report of
zero. This example sits exactly at the switching threshold. It gives
no average-case estimate or general result for redesigned switches.

[Lean](PhaseDrift.lean) proves the exact joint bound in `bits` and the
independent-error obstruction in `jitter`. Run `sh atlas/check-phase-drift.sh`
and `python3 -B -m unittest atlas.test_phase_drift`.
