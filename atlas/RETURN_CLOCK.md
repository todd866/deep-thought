# What does a clock reveal about the system that drives it?

A numerical example with four complex amplitudes illustrates the distinction.

| Initial modes | Rate | Interval between events | Sum of modes |
|---|---:|---:|---:|
| (1, 2, 0, 1) | 7 | 1/7 | 4 |
| (2, 3, 1, 2) | 19 | 1/19 | 8 |
| (i, 1+i, −1+i, i) | 7 | 1/7 | 4i |

All three generate the same sequence of reported site values. A reference
clock separates the second row from the others. An additional complex
reading halfway through one interval distinguishes all three.

## The law and the instrument

Use the [moving blind spot](MOVING_BLIND_SPOT.md) with n ≥ 2. For initial
amplitudes x define the rate and evolution by

    v(x) = 1 + Σₖ |xₖ|²
    Xₖ(t) = xₖ exp(2πik v(x)t/n).

The rate is conserved. The flow composes and reverses, even though
changing one amplitude can change every rotating mode's speed. This
is a chosen nonlinear rescaling. It preserves the underlying orbits.

The instrument stores the nonzero initial value x₁ privately and
registers returns of (X₁(t)/x₁)ⁿ to 1. These occur exactly at t = m/v(x)
for integer m. An event counter supplies m, starting at zero. Report the
Fourier sites except j = −m mod n at that event. The record omits the
trigger reference, the raw clock mode and elapsed intervals. An interval
measurement requires an independent time standard.

## Geometry of indistinguishable states

[ReturnClock.lean](ReturnClock.lean) proves the following results.
Write S(x) = Σₖ xₖ, the initially omitted site.

* **Event counts and site readings.** Two records agree exactly when
  the initial spectra differ by a common complex offset. For each target
  sum z, exactly one algebraic candidate has that record and S(y) = z.
  The clock requires z ≠ S(x) − n x₁, since this one candidate has y₁ = 0.
* **Add a measured interval.** For matching records,
  n(v(x) − v(y)) = |S(x)|² − |S(y)|². Thus the allowed sums lie exactly
  on the circle |z| = |S(x)|, subject to the same exclusion. Every
  interval is identical along a trajectory. Measuring more adds nothing.
* **Expose the reference or read between events.** Giving out x₁
  determines the state. So does one exact complex site value at the
  midpoint of an interval, even without disclosing the interval length.
  This requires extra measurement capability.

The candidate is yₖ = xₖ + (z − S(x))/n. This affine map and its inverse
S are continuous. Hence the timed possibilities form a point if S(x)=0,
a circle if the excluded point misses it, or a punctured circle if it
lies on it. The last case occurs in the first example at z = −4.
Lean establishes the exact sets. This topological interpretation follows
from the affine parametrisation.

The model presupposes a real evolution parameter, a calibrated trigger
and a counter. It separates event order from elapsed duration without
deriving time itself. It makes no claim about relativistic time dilation.

Run `sh atlas/check-return-clock.sh` to audit the Lean results and
`sh atlas/check-tests.sh -p test_return_clock.py` for trajectory checks.
