# When one continuous memory variable is insufficient

[One lagging variable](LAG_CONTRAST.md) can produce a history effect.
Here the question is how accurately **any** continuous real-valued
summary of a history can predict two signed responses together.

## Sharp error for two lags

Take histories (x, y, −x, −y, 0) with |x|, |y| ≤ 1. Each history and its
negative have the same final observation and unordered readings. Starting
at zero, update a scalar by multiplying by r and adding each reading.
The outputs at r = 1/2 and 3/4 form the target pair

    A = −3x/16 − 3y/8
    B = −63x/256 − 21y/64.

Measure error by the larger absolute error in the two outputs. Among
all continuous encoders into one real number and all deterministic
decoders using only that number, the smallest worst-case error is
**7/160 = 0.04375**. Two scalars suffice for exact recovery. These are
signed readings. Taking magnitudes would destroy the opposite-sign
distinction used in the proof.

For a continuous encoder E, the difference E(p) − E(−p) changes sign
between opposite corners. Somewhere on the boundary it vanishes by
the intermediate value theorem. There the decoder makes the same
prediction for two opposite target vectors. The inverse equations

    x = (32/3)A − (256/21)B
    y = −8A + (128/21)B

force at least one magnitude to be at least 7/160 when max(|x|,|y|) = 1.
The bound is attained. Store u = y + (37/60)x and predict the responses
for (0,u). The errors have opposite signs and absolute value 7|x|/160.
At (1,−37/60) and its negative, u vanishes.

## What can be inferred from finitely many observations?

The separate theorem `observed` needs no lag equation. Suppose a finite
set S covers the boundary to distance δ in the maximum norm. Observe
the response at p and −p for each p in S. Assume the complete prediction
map has Lipschitz constant at most L and fits each observed response
within ε. For any continuous scalar encoder there must be some p in S
with

    distance(observation(p), observation(−p)) ≤ 2(ε + Lδ).

This follows by finding a sample near an encoder collision and applying
the triangle inequality twice. If every measured separation exceeds
this bound, the specified scalar model class fails. Include measurement
uncertainty in the error budget. L needs independent justification
between samples. A finite table alone can be memorised using distinct
scalar labels with an arbitrarily steep decoder.

For example, on the exact grid with spacing 1/60 along each edge, δ is
1/120. The minimum target separation is 7/80. With L = 1, ε must be
at least 17/480. This finite bound is weaker than the continuum result.

A scalar plus a separate variable supplied to the decoder lies outside
the claim. This result concerns continuous real coordinates and fixed
readouts. It does not measure biological state dimension or establish
novelty of the underlying antipodal argument.

[Lean source](LagWidth.lean) · Run `sh atlas/check-lag-width.sh` and
`python3 -B -m unittest atlas.test_lag_width`. The rational test checks
the recurrences, inverse, minimum grid separation and attaining decoder.
