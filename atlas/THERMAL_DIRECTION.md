# When does a hidden thermal correlation determine the best reading direction?

Use k positive even source bits and the [unmarked reversible record](TIME_DIRECTION.md)
with k+1 blocks. Present it in a fair random direction at a uniform random
offset. There are two clues to direction. The fixed opening bit favours the
reading with more possible starts. A boundary condition on the source can
favour the opposite reading.

**The exact minimum integer local match weight for the parity rule to be
optimal on every mixed record is k(k−1)/2**, relative to mismatch weight 1.
Ties count as optimal. This is a worst-case decision threshold. All messages
still have positive probability at every finite match weight.

| Source bits | Minimum match weight | Probability of preferred parity there |
|---:|---:|---:|
| 4 | 6 | 63.02% |
| 10 | 45 | 82.06% |
| 40 | 780 | 95.13% |
| 100 | 4,950 | 98.02% |

The final column is the mass of one parity class. On an equally spaced pulse
train a direction guess breaks even, so with random tie breaking the parity
reader also gets half the mass of that exceptional record.

## Local model

Use the [existing chain](LOOP_PREFERENCE.md) of hidden binary phases. Each
visible bit labels one edge. Give weight M when adjacent phases differ by
the indicated XOR and 1 otherwise. Sum over hidden phases subject to
opposite endpoints. This boundary condition is supplied. It favours an
odd number of ones. At even k this is the [unique perfect orientation
code](HIDDEN_DIRECTION.md) in the hard constraint limit with fair proper
source marginals.

Set q = M−1. The unnormalised visible weight is A+B for odd parity and
A−B for even parity, with A=(q+2)^k and B=q^k. Equal endpoints swap the
weights. Free endpoints remove the preference. All three give the same
uniform law after deleting any one visible bit. The sign comes from the
chosen boundary. The calculation assumes equilibrium sampling before
running the transfer.

A visible-only positive Gibbs model cannot reproduce this nonzero bias
if every additive term misses some visible coordinate. Indeed, write P
for the density relative to uniform and include normalisation in log P.
Every such term g gives zero when summing (P−1)g over all words, by pairing
the two completions of a deletion. For log P their sum is still zero,
but each (P−1)log P is nonnegative and strictly positive wherever P differs
from one. This obstruction permits a full-order visible interaction.

## Competition between the two clues

Let h count ones in the frame including the fixed one. Consider the reading
with even h, so its message has odd parity. Its [likelihood](DIRECTION_ODDS.md)
is proportional to h(A+B). Reversal gives (k+1−h)(A−B). The hardest case
has h=2, attained by a message with just one one. Thus the exact criterion is

    (k+1)(M−1)^k ≥ (k−3)(M+1)^k.

[BiasPower.lean](BiasPower.lean) converts this into the integer threshold
without numerical root finding. Write z_j for the difference of the two
powers divided by their sum, taking the larger first. The recurrence
(M+z_j) z_{j+1} = 1+M z_j yields M z_j ≤ j and
3M²(j−M z_j) ≤ j(j²−1). These bounds suffice at the threshold and one
integer below, with small sizes handled separately.

If M = exp(ΔE/(k_B T)), the local energy preference at the integer cutoff
is k_B T log(k(k−1)/2). The continuous criterion above applies by the same
algebra for real weights, while the Lean chain uses integer weights. This
energy difference is not a heat cost per operation. The model assumes its
interaction, a boundary preparation and an ordered update rule.

## Verification

Run `atlas/check-visible-gibbs.sh`, `atlas/check-bias-power.sh` and
`atlas/check-thermal-direction.sh` for the visible obstruction, integer
inequalities and [decoder theorem](ThermalDirection.lean). Run
`python3 -B atlas/test_thermal_direction.py` for hidden-spin enumeration,
direct circular decoding through k=12 and integer cutoffs through k=1000.
