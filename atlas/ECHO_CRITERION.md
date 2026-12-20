# Which vanishing delays identify every oscillator history?

For the [fixed countable bank](ALIGNED_TAIL.md), take one scalar reading
at each time (2π/5)5ⁿ + δₙ, where the known real delays tend to zero.
A history fits a record when the sum of squared discrepancies is finite.
All indices start at zero and the oscillator coefficients lie in [−1,1].

**Every record fits at most one history if and only if**

    Σₙ |δₙ|²ᵏ diverges for every positive integer k.

[Lean](EchoCriterion.lean) also includes k = 0, which always gives the
divergent sum of ones. The test applies to irregular and signed shifts.

| Delay | Outcome |
|---|---|
| 1/log(n+2) | Unique if a history fits |
| 1/(n+2)ᵖ for any real p > 0 | Distinct histories can fit the same record |
| 0 | Even a whole infinite tail can hide |

## How the counterexample works

The earlier [analytic argument](SHRINKING_ECHO.md) proves sufficiency.
Any two distinct signals separate by at least some power of time near
zero. To prove necessity we need signals that cancel to arbitrary order.

Start with F(t) = sin(t). At step k replace the signal by

    [F(t/5) − 5⁻ᵏ F(t)] / 10.

If F(t) = tᵏ g(t), the new signal contains the factor g(t/5) − g(t).
It vanishes at zero. Analyticity supplies another factor of t. Each
step adds at most one slower oscillator, preserves the coefficient
bounds and leaves the fastest coefficient nonzero.

After k steps the signal is bounded near zero by a constant times |t|ᵏ.
For n > k all its modes have completed whole turns at the original
sampling time, so a delayed reading is exactly F(δₙ). If the displayed
series converges for this k, the entire signal fits the zero record with
finite squared error. Scaling the coefficients fits any prescribed
positive budget, with a correspondingly smaller difference in histories.

For an inverse power, choose an integer k with 2pk > 1. For example,
p = 0.001 needs at most 502 modes by this construction. This is an
upper bound on the witness size. No minimality is claimed.

These are infinite-record guarantees for known sampling times and this
specific oscillator spectrum. They give no finite observation deadline
and no protection against persistent errors with infinite total square.

Run `sh atlas/check-echo-criterion.sh` and
`sh atlas/check-tests.sh -p test_echo_cancellation.py`.
