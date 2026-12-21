# Twenty-two readings are necessary and sufficient for the full margin

A bank reads one of twelve phase levels. At fixed reference angle θ each
sensor reports g sin(t − θ) + b with an additional error strictly smaller
in magnitude than η. The gain g ≥ G > 0 and offset b are common and
unknown. Errors can vary separately. Timing error is at most π/24 − d,
where 0 < d ≤ π/24. All angles are in radians.

For any decoder, the largest possible open error radius is G sin d.
A finite bank attaining it must include both directions at every threshold
iπ/12 for i = 1 through 11, with the opposite direction π further round
the circle. These are 22 distinct directions. This counts simultaneous
scalar readings in this model, without a claim about hardware counts.

## Why adding more directions eventually stops helping

Take neighbouring levels whose phases approach the shared boundary x
from either side to x ± d. Their half-difference at angle θ is
G sin d cos(x − θ) before offset. An unknown offset can subtract any
constant from this whole vector. Centre the largest and smallest entries
around zero. If the remaining magnitude everywhere is below η, the
two levels can give exactly the same measurements by meeting halfway.

No cosine exceeds one in magnitude. Achieving the full margin therefore
requires both +1 and −1 at each boundary. Neither direction can serve
two distinct thresholds within this half-turn. Conversely, subtracting
each opposing pair and dividing by two removes the offset while keeping
the error below η. Counting positive differences recovers the level.

The [equilateral layout](TRIAD_READ.md) already reaches 75% of this
ceiling with three readings. The result leaves the best intermediate
radii for 3 through 21 readings open. It concerns worst-case recovery
with arbitrary shared offset and bounded errors, without averaging
assumptions or sequential adaptation.

[Six Lean theorems](RankCeiling.lean) · Run `atlas/check-rank-ceiling.sh`.
The main statements are `ceiling`, `poles`, `minimum` and `attain`.
