# Exact noise tolerance for three phase sensors

Use the [three fixed sensors](RANK_BIAS.md) at 30°, 90° and 150°.
Their common offset can be arbitrary and their shared gain is at least
G > 0. Each reading then receives a separate additive error of magnitude
strictly below η. The model permits every combination of errors.

For a maximum timing error b in [0, π/24], set d = π/24 − b. A decoder
can recover all twelve levels for every allowed observation exactly when

    η ≤ G sin(d) / 4.

For G = 1 and b = π/48 this gives an open radius of 0.0163508 in
unit-amplitude sensor readings. The [eleven calibrated sensors](RANK_NOISE.md)
have four times that radius. Both the available sensors and the calibration
assumptions change, so the comparison cannot isolate either effect.

## Why the factor four is exact

For errors a, b′ and c, the sum of the absolute contrast errors before
normalisation is |a−c| + |a+c−2b′| < 4η. Projection onto any reference
direction preserves this upper bound. Each ideal projected magnitude
is at least G sin(d), so sign counting succeeds.

For the converse take levels 5 and 6 at phases π/2 − d and π/2 + d,
with gain G. Give them opposite offsets of magnitude 3G sin(d)/4.
The three readings can then each reach the same midpoint with errors
of magnitude G sin(d)/4. Any larger open radius admits both explanations
of one observation. This rules out every decoder for this layout.

If gain may approach zero, no positive uniform noise radius survives.
At d = 0 the open bound η = 0 admits no observations. The two phases
already coincide there, so even exact readings cannot distinguish them.

[Lean proof](BiasNoise.lean) · Run `atlas/check-bias-noise.sh` for all six
theorems. The optimum over different sensor angles remains open.
