# What must the environment record?

For the two mirror preparations in [Delayed readout](DELAYED_READ.md),
one additional bit per ring suffices to recover the original choice
from the exact final state and known number of waits. The encoder sees
only the disturbances. At the ambiguity threshold this is optimal, even
for a central encoder that pools all the disturbance logs.

## One bit with exact measurements

After n unwrapped parallel updates let s = (2/21)(7/10)^n. Start h at
zero. For each kick d, replace h by 0.7h + d.x − d.y. The final side
difference x−y is h−s for left and h+s for right. Consequently

    u = h/(2s)
    y_obs = (x−y+s)/(2s) = u + bit.

Here bit is zero for left and one for right. Send the parity of floor(u).
The parity of floor(y_obs) differs exactly for right, including negative
offsets and integer boundaries. Lean uses true for even parity and the
fraction tests use 0 for even parity. Both compare the two parities.

The output is one bit. Computing it still uses an exact real accumulator.
This recovers a binary preparation, not the kick sequence. Below the
collision threshold the final state suffices on its own. At or above it,
N rings can give identical evidence for every one of the 2^N words, so
any exact auxiliary record must have at least 2^N possible values.

## With error in the final scalar reading

Suppose the encoder knows u exactly and a decoder receives only its label
and a perturbed y_obs. Require correctness for every absolute error
strictly below δ. The following limits apply when u covers [0,2]. This
whole interval is reachable after eight steps with kicks bounded by 1/30.

| Labels available | Guaranteed normalized error |
|---|---|
| Two | No positive uniform tolerance |
| Three | Every error strictly below 1/6, optimal |

For three labels send floor(3u/2) modulo 3. If the label is j, decode
by the parity of floor(y_obs + 1/6 − 2j/3). This works on the entire
real line. In the original x−y coordinate the tolerance is s/3, which
shrinks with delay. The theorem assumes an exact label and does not
model errors in h or noise on the label channel.

Why the jump? Two offsets whose opposite-bit observation intervals
overlap must have different labels. With two labels, nearby offsets
must agree because they both conflict with an offset one unit ahead.
Chaining this agreement from 0 to 1 contradicts the required split.
For δ above 1/6, the same argument uses two distinct conflicting labels
at distances 2/3 and 4/3. Even three labels then force local agreement.

[Lean proofs](SlipSchedule.lean) include `tagRecovery`, `sideCapacity`,
`normalizedGap`, `offsetRange`, `twoFragile`, `threeRobust` and `tritLimit`.
[Exact tests](test_slip_tag.py) cover collisions, negative offsets, bin
boundaries and the reachable interval. Run `sh atlas/check-slip-schedule.sh`
and `sh atlas/check-tests.sh -p '*slip*.py'`.

## The exact rule for any number of labels

Let the environmental observer measure v with |v−u| ≤ α. The final
observer receives the label chosen from v and a reading y with
|y−(u+bit)| < β. For arbitrary real offsets u, α ≥ 0, β > 0 and an
integer m ≥ 2, Lean's `labelLaw` proves that reliable recovery for every
allowed pair of errors is possible exactly when

    α + β ≤ 1/2 − 1/m.

The strict inequality on the final reading matters at equality. The
errors may have opposite signs. Their relative effect can fill the
entire open interval of radius α+β, which proves necessity as well as
sufficiency of adding these worst-case budgets (`jointIff`).

| Environmental labels m | Maximum combined radius |
|---|---|
| 2 | 0 |
| 3 | 1/6 |
| 4 | 1/4 |
| 8 | 3/8 |
| 16 | 7/16 |

**Construction.** Send j = floor(mv/2) modulo m. Return the parity of
floor(y + 1/2 − 1/m − 2j/m). The unknown multiple of m in the bin
number contributes an even integer and disappears from the parity.
This works for negative offsets as well (`residueWorks`).

**Converse.** Suppose the combined radius is larger. Place m offsets
2/m apart in [0,2]. Every pair must use different labels because their
opposite-bit reading intervals overlap. Slide the grid a little. The
new leftmost point still conflicts with the other m−1 original points,
so it must keep the old leftmost label. Chaining small shifts through
one whole grid spacing forces adjacent points to share a label, a
contradiction. This argument assumes no continuity of the encoder
(`labelLimit`).

In ring units the separation is 2s = (4/21)(7/10)^n. Multiply the
normalized radius by 2s when both errors are measured in side-difference
units. More labels cannot compensate indefinitely for fixed absolute
errors as the signal decays. The theorem treats arbitrary offsets and
an error-free label channel. A restricted offset range or correlated
errors can change the limit.

[Fraction checks](test_slip_labels.py) exercise every label for m = 3
through 12, including negative bin boundaries and errors on both sides
of the threshold.
