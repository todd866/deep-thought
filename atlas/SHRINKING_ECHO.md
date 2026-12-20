# Arbitrarily small changes in timing can restore uniqueness

Keep the [same countable oscillator system](ALIGNED_TAIL.md), scalar
sensor and [finite cumulative squared-error assumption](ECHO_BUDGET.md).
With readings at Pₙ = (2π/5)5ⁿ, any positive budget allows a common
record for infinitely many free coefficients after a fixed prefix.

Give the observer any positive timing allowance ε. Move reading n to

    Pₙ + δₙ,     δₙ = ε log(2) / log(n+2).

Every delay is positive, at most ε, and tends to zero. At most one
bounded coefficient sequence can fit the entire new record with finite
total squared error. For chronological order one can simply cap ε at
one model time unit, below the smallest original gap.

## Why a tiny delay matters

At Pₙ, modes j < n have completed whole cycles. Delaying by δₙ makes
those modes replay exactly what they did at time δₙ. All remaining
modes together change this comparison by at most (5/2)5⁻ⁿ, a sequence
with finite sum of squares. Hence any data fitting the delayed schedule
also fit samples of the signal near its origin under some finite budget.

The signal extends analytically to the complex plane. On any bounded
disk, a uniform exponential bound on the sine terms leaves a summable
geometric majorant. If two histories differ, their signals differ
somewhere by the earlier exact identification theorem. The identity
theorem and local analytic factorisation therefore give constants a > 0
and a finite integer k with |Y₁(t)−Y₂(t)| ≥ a |t|ᵏ near zero.

For logarithmic delays, the series of |δₙ|²ᵏ diverges for every finite
k. The squared difference cannot have a finite sum, so the two histories
cannot fit the same data. The proof allows any vanishing schedule with
this divergence property. It supplies a sufficient condition.

## Limits

This is uniqueness with an infinite record. High-order cancellations can
make finite observations extremely uninformative. The observer must
know and implement the chosen times, whose absolute precision becomes
demanding as Pₙ grows exponentially. Persistent bounded errors and
uncontrolled clock jitter are outside this guarantee.

[Lean proofs](ShrinkingEcho.lean) · [Numerical checks](test_shrinking_echo.py)

Run `sh atlas/check-shrinking-echo.sh` and
`sh atlas/check-tests.sh -p test_shrinking_echo.py`.
