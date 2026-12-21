# One smooth plane map, two arbitrary binary histories

Fix any two bi-infinite binary sequences v and h. The same smooth,
invertible update on the real plane admits a point whose first coordinate,
thresholded at 1/2 on even steps, reads v. At odd steps the very same
threshold reads h. Every encoded orbit stays in the unit square.
Distinct pairs give distinct initial points.

Thus even a complete past and future record at one sampling phase
leaves every possible intervening binary history available. The visible
sequence can itself be irregular. Freedom to choose both histories
is a set-theoretic statement without a probability assumption.

## Construction

Interleave the sequences. In base four encode the present and future
in x, and the reversed past in y, using digits 0 and 3. A smooth
gate G is zero on x ≤ 1/4 and one on x ≥ 3/4. Perform two updates.

    y′ = y/4 + 3 G(x)/4
    x′ = 4x − 3 G(y′)

The first moves the leading digit into the past. The second removes
it from the future. On encoded points G(y′) recovers the same digit.
Each update is invertible on the entire plane. Exchanging x and y
conjugates the map to its inverse. The invariant encoded set realises
the familiar two-sided binary shift. No novelty is claimed for that
mechanism.

## What the construction costs

Any additive error strictly below 1/4 in the measured coordinate
preserves the bit. This is measurement tolerance only. Arbitrarily
late digits require arbitrarily precise initial conditions. The model
stores the sequences in the initial point and generates no new random
information. It uses two real coordinates, so a long or complex record
alone cannot establish high geometric dimension. The hidden history is
relative to the sampling schedule. Reading every update reveals both.

[Seventeen Lean theorems](SilentShift.lean) · Run `atlas/check-silent-shift.sh`.
See `reverse`, `timeReversal`, `smoothTick`, `channels`, `histories`,
`faithful` and `noise`. Compare [periodic hidden offsets](LAG_PLATEAU.md).
