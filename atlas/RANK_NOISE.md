# Timing error and signal noise share one margin

For the [two-bank writer](PULSE_RANK.md), let b be the maximum absolute
timing error on either input, in phase units. Set d = π/24 − b. For
0 ≤ b ≤ π/24, the sharp open radius for additive error on each signed
area is **sin d**. Timing errors may reach b. Each of the 22 signal
errors must have magnitude strictly below its own common bound η.

| Timing budget b | Signal radius, unit amplitude |
| --- | ---: |
| 0 | 0.130526 |
| π/48 | 0.065403 |
| π/24 | 0 |

At the last endpoint the strict zero noise condition is empty. With
timing errors allowed to reach π/24, even noiseless inputs can coincide.
The earlier noiseless result used strict timing errors.

## Why the limit applies to every decoder of these samples

All ideal comparisons remain at least sin d from zero. Counting signs
therefore works. Conversely, write labels 0 and 1 and push the second
phase of each toward their shared boundary π/12. They reach π/12 ± d.
For every reference direction, the midpoint of the two sine readings
differs from each by at most sin d. A larger open noise radius admits
that same entire vector for either label. Even access to the analogue
magnitudes cannot disambiguate it.

This is a worst-case result for the fixed encoder, unit vectors, and
additive errors after signed-area measurement. It assumes no probability
distribution. Common rotation still cancels before this noise is added.
Other encoders, correlated noise restrictions and physical costs remain open.

[Lean proof](RankNoise.lean) · Run `atlas/check-rank-noise.sh` to audit
the five theorems including the equivalence in `sharp`.
