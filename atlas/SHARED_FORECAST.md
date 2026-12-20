# The cost of choosing the question after recording

Suppose we see all present cosines and can take one extra continuous
real reading. Two independent unit oscillators rotate at rates 1 and
1/(2m), with m a positive integer. The question is to predict both
cosines at either π/2 or mπ. Error is the sum of squared errors.

| When the question is known | Best worst-case error |
| --- | ---: |
| Early forecast specified before recording | sin²(π/(4m)) |
| Late forecast specified before recording | 0 |
| Either forecast requested after recording | 1 |

At the early time, reading the fast oscillator's sine leaves only a
small error from the slow one. At the late time, the fast oscillator
has turned a whole number of half-turns, so its original cosine suffices.
The slow oscillator has turned exactly a quarter-turn.

Increasing m makes both separate forecasts arbitrarily accurate while
the best shared guarantee stays at one. The late horizon grows with m.
The same record must support either question, with no new measurements.
The decoder can depend on the question.

## Arbitrary horizons

With n phases and k extra jointly continuous real readings, a single
record achieves squared error budgets r(t) exactly when **one fixed set**
S of at least n−k coordinates satisfies

    ∑ᵢ∈S sin²(θᵢ(t)) ≤ r(t)   for every t.

One pair from the [phase reversal theorem](POLY_PHASE.md) supplies the
same S for every horizon. For each question the shared prediction on
that pair incurs at least this much average loss across the pair. The
worse member can vary with the question. Conversely, reading the sines
outside S attains these bounds. This covers nonlinear continuous
measurements and arbitrary deterministic decoders.

If each oscillator reaches a quarter-turn at some requested horizon,
every budget strictly below one at every horizon requires n extra
readings. The quarter-turns need never coincide. This applies to all
nonnegative times with known positive rates.

[Lean](SharedForecast.lean) proves the criterion, the all-times result,
and the arbitrarily small separate versus unit shared gap. The exact
individual entries follow from the [single-time formula](PHASE_FORECAST.md).
Run `sh atlas/check-shared-forecast.sh` and
`sh atlas/check-tests.sh -p 'test_*forecast.py'`.
