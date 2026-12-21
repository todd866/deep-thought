# How much error still forces a visible collision?

Request any unit phase z. Track the visible complex outputs A and B
for inputs +1 and −1 as a gate runs. Their initial difference must
be independent of the request. Both outputs must vary continuously
with the request and gate parameter. The targets are z and −z.

If the outputs never coincide, some request has final error

    max(|A − z|, |B + z|) ≥ 1 + |A − B|/2.

This is chord distance in the complex plane. The two targets are 2
apart. In particular, even errors up to and including 1 on both
outputs, uniformly across requests, force a collision. When the whole
gate preserves distances, the full separation must then be hidden
outside the visible output as in [Full transfer](PHASE_TRANSFER.md).

## Proof and sharpness

Normalise the half-difference V = (A − B)/2 to unit length. If it
never vanishes its direction starts constant. The winding obstruction
forces it to finish opposite some requested z. There the error in V
is exactly 1 + |V|. The triangle inequality bounds that error by the
larger individual error. This proof assumes no linearity or isometry.

For any required visible fraction 0 < r ≤ 1, the smallest possible
worst error with |V| ≥ r throughout is **1 + r**. A deliberately
uninformative optimal controller ignores z. It lowers the visible
coefficient s continuously from 1 to r, rotating the remaining
amplitude into a spare register with coefficient √(1 − s²).
Its visible outputs end at ±r. The request −1 attains the bound.
Thus 1 is the infimum over collision-free controllers and is never
attained by one. The construction is a benchmark for the cost of
avoiding collisions, not a useful accurate rotation algorithm.

Run `atlas/check-phase-margin.sh` for [PhaseMargin.lean](PhaseMargin.lean).
