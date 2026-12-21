# A full phase box hidden from an infinite binary record

For any positive number L of phase coordinates, encode a word at phases
0 and π. Independently displace each initial coordinate by up to π/3
(60 degrees) in either direction. For a fixed law in this construction,
every point of that L-dimensional box gives the same binary observation
at every nonnegative integer step. Distinct states remain distinct.
The offsets rotate through the coordinates and return after L steps.

## Keeping the signal stable without erasing the offsets

This changes the [earlier smooth map](LAG_PHASE.md). Before computing
its feedback angle, feed each phase through a smooth function which
returns 0 for cosine at least 1/2 and π for cosine at most −1/2.
The intermediate region smoothly joins the two constant regions.
Only the feedback calculation uses these flattened values. The update
moves the original phases and adds the chosen angle to the first phase
as it wraps to the end. The inverse subtracts the same angle.

Lean proves an exact decomposition. Starting at a code point x with
offset v, the state at step k equals the original code orbit of x
plus the cyclic permutation of v by k places. The cosine sign reader
therefore follows the binary law indefinitely. Complementary laws still
agree for the first L observations and disagree on the next one, even
with these initial offsets.

## Two distinct limits of inference

For a fixed law, the entire binary history leaves continuous initial
coordinates undetermined. For a fixed starting state, the first L
observations leave the feedback law undetermined. Observing analogue
phase values can reveal differences hidden from the sign reader.

The 60-degree bound is sufficient for this designed discrete-time
diffeomorphism on real phase coordinates. No new disturbance is added
after initialisation. The construction establishes neutral persistence,
without attraction, ongoing noise correction or an autonomous physical
flow. The offset cycle need not be the period of the whole state.

[Fifteen Lean theorems](LagPlateau.lean) · Run `atlas/check-lag-plateau.sh`.
See `exactMotion`, `robust`, `cycle`, `hidden` and `divergence`.
