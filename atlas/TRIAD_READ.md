# Three evenly spaced sensors triple the noise radius

Keep the twelve phase levels, the timing budget, and the common unknown
offset and gain from the [earlier layout](BIAS_NOISE.md). Change the
sensor angles and use the corresponding projection to read the phase.

| Reference angles | Sharp open error radius per sensor |
| --- | --- |
| 30°, 90°, 150° | G sin(d) / 4 |
| 90°, 210°, 330° | 3 G sin(d) / 4 |

G > 0 is the lower bound on gain. For timing error at most b in phase
units, d = π/24 − b, where 0 ≤ b ≤ π/24. At G = 1 and b = π/48
the radii are 0.0163508 and 0.0490523. Errors may vary separately
across sensors and must be strictly smaller than the specified radius.
At d = 0 even exact readings can coincide.

## Why the geometry matters

Set x = t − π/2. Before gain and offset the three readings are
sin x, −sin(x + π/3), −sin(x − π/3). The negative signs shift the
last two references by half a turn. To read a threshold y relative to
π/2, take the dot product with the corresponding three cosine weights
and multiply by 2/3. The weights sum to zero, cancelling the offset.
The result without sensor noise is g sin(x − y).

The absolute weights before scaling sum to at most two. Hence each
projected error is below 4η/3 for sensor errors below η. The earlier
geometry allowed amplification up to 4. Counting projected signs
recovers every level within the improved radius.

For the converse, levels 5 and 6 can reach π/2 ± d. At gain G, choose
opposite offsets of magnitude G sin(d)/4. Each sensor can then reach
the same midpoint from either level at cost 3 G sin(d)/4. Any larger
open radius defeats every decoder for these three angles.

[Six Lean theorems](TriadRead.lean) · Run `atlas/check-triad-read.sh`.
The comparison allows a full circle of reference directions. It does
not establish optimality among all possible angle choices or account
for the physical cost of building the references.
