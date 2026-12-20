# When hidden phases matter for prediction

Suppose we know every present cosine and the rotation θᵢ that each
independent unit oscillator will undergo before a chosen forecast time.
We may add k jointly continuous real measurements of the present state.
The forecast can be any deterministic function of the resulting record.

The least achievable worst-case sum of squared errors in the future
cosines is the sum of the n−k smallest values of sin²(θᵢ). The observer
can be chosen for that forecast time.

A half-turn is perfectly predictable from today's cosine. A quarter-turn
depends entirely on today's missing sine. With rotations 0, π/6, π/2
and one extra reading, measuring the third sine leaves worst-case total
squared error 1/4. No continuous mixture of all three phases improves it.

## Why the formula is exact

The [phase reversal theorem](POLY_PHASE.md) gives two indistinguishable
states that are opposite on at least n−k coordinates. On each such
coordinate matching cosines force both real parts to vanish. The future
cosines are therefore ±sin(θᵢ). Any common forecast p incurs average
squared error p² + sin²(θᵢ) across the two states. Sum first, then take
the worse state. The same state must incur at least the stated total.

Conversely, record the sines for the k largest weights. Predict those
coordinates exactly. Elsewhere predict the present cosine times cos(θᵢ).
The omitted term has magnitude at most |sin(θᵢ)|.

[Lean](PhaseForecast.lean) expresses the threshold without sorting.
A budget r is achievable exactly when some subset of at least n−k
indices has weight sum at most r. Since weights are nonnegative this
is equivalent to the sorted formula. The predictor must agree on equal
records. Its continuity is unrestricted.

This is a worst-case result for known independent rotations and exact
measurements. It does not model unknown couplings or an evolving sensor
policy. Run `sh atlas/check-phase-forecast.sh` for the Lean audit.

For a common rotation t the threshold simplifies to (n−k) sin²(t).
It can fall back to zero without another measurement. The hidden
distinctions persist while their relevance to the forecast changes.
Run `sh atlas/check-tests.sh -p test_phase_forecast.py` for grid tests.
