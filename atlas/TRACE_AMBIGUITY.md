# A whole noisy trace can miss a stationary oscillator

[TraceAmbiguity.lean](TraceAmbiguity.lean) compares two global critical
solutions of the same size. Both start with C(0) = 2. An observer knows
the population size and sees the curve y(t) = 2/(1+t²) on [0,T] with
absolute error at most ε at every instant. Errors may be correlated
throughout the interval. Fix T > 0 and put d = T²/(1+T²).

## Exact worst-case error for the largest cosine

For 0 < ε ≤ d, the smallest possible worst-case absolute error in
estimating maxᵢ cos aᵢ(T), over all finite population sizes, is **d**.
This target ignores permutations of the blocks and independent reflections.
Even a deterministic estimator given the entire reported curve and size
cannot beat the midpoint 1−d, which requires no measurement.

* Lower bound (`indistinguishable`, `extreme`). Choose n = ⌈6 exp(T)/ε⌉.
  In the synchronized solution all cosine readings at T equal 1−2d.
  In the second solution one block remains stationary, so the maximum
  is 1. Its collective reading differs from the reported curve by at most
  6 exp(t)/n throughout the interval. Any common estimate misses one
  endpoint by at least d. The theorem `individual` gives the same lower
  bound for a specified block in the construction.
* Upper bound (`extreme_upper`). The largest cosine is at least the
  population mean C(T)−1 ≥ 1−2d and at most 1 for every critical
  common launch. The midpoint attains the lower bound.

At T = 1 and ε = 0.001, n = 16,310 suffices. The two maxima are 0 and 1.
The construction supplies a sufficient size, with no minimality claim.
The bound applies uniformly over population sizes. It does not say that
one finite population remains ambiguous as ε tends to zero.

## Variance behaves differently

For the same report the terminal variance has minimax absolute error
of order ε at fixed T, uniformly over population size. The synchronized
variance vanishes. The stationary block alone forces variance at least
d² ε/(12 exp(T)) in the other solution. The theorem `aggregate` gives
half this separation as a lower bound on the error of any estimator.
Conversely `aggregate_upper` bounds the error of estimating zero at any
earlier time by K(T) 4T(1+T²)² ε, with the conservative constant from
[PhaseMotion](PhaseMotion.lean). This upper bound uses the terminal reading
alone. It concerns the specified reference report.

At zero error [PopulationRigidity](PopulationRigidity.lean) fixes the whole
cosine history. Thus exact identification at the reference curve coexists
with failure of uniform stability for the maximum. The example does not
address independent random noise, additional sensors or interventions.

## How many blocks can hide a stationary member?

Fix n ≥ 2, m = n−1 and 0 < T ≤ π√m/2. Assume critical energy and C(0) = 2.
For a block whose cosine stays 1 throughout [0,T], the smallest possible
uniform error relative to the specified reference curve is

    Δₘ(T) = 2/(1 + m sin²(T/√m)) − 2/(1+T²).

**Verified necessity.** [FrozenLimit.lean](FrozenLimit.lean) proves the
lower bound. Center the n cosines. The stationary entry is 2−C above
the mean, so the other entries sum to its negative. Cauchy gives
m V ≥ (2−C)². With Y = 2/C−1 the critical speed inequality then gives
m Y′² ≤ 4Y(m−Y). Lean uses f = 2Y−m and differentiates arcsin(f/(m+η))
for η > 0, taking η down to zero only after comparison. This avoids
division by zero at launch or a turning point. It gives
Y(t) ≤ m sin²(t/√m) until the first turn of the comparison trajectory.
In particular an error below Δₘ(T) rules out a continuously stationary
block. A block returning to its initial angle at T need not be stationary.

**Verified attainment.** [FrozenOrbit.lean](FrozenOrbit.lean) uses the
global solution with one stationary block and identical moving blocks.
The variable Y = 2/C−1 obeys a linear forced oscillator equation,

    Y″ = 2−4Y/m,    Y(0) = Y′(0) = 0.

The difference from m sin²(t/√m) has conserved quadratic energy with
zero initial value. This proves equality at all times, including turns.
The optimality comparison with other populations is restricted to the
first turn. Past it, the same solution continues to oscillate.

**Verified monotonicity.** Put x = t/√m in [0,π/2]. The derivative
of the gap with respect to x has the sign of

    (x−sin x cos x) + 2m x sin x (sin x−x cos x)
      + m² x sin x (sin³ x−x³ cos x).

All three terms are nonnegative. For the last, Lean derives
sin x ≥ x−x³/6 ≥ 0 and cos x ≤ 1−x²/2+x⁴/24 by derivative comparison.
The resulting lower bound for sin³ x−x³ cos x is x⁷(9−x²)/216.

The theorem `detection` therefore gives an if-and-only-if test for the
entire reference report by its endpoint error. The theorem `midpoint`
does the same when both trajectories may deviate from a shared report.
The existential statement allows the block label to be specified in
advance. It does not identify a hidden block in an observed system.

**Numerical boundary.** At T = 1, ε = 0.001, the first qualifying size
is 168 blocks. At n = 167 the gap is about 0.0010042174, while at
n = 168 it is about 0.0009982029. If the report may instead be chosen
to fit both the synchronous and stationary trajectories, the midpoint
curve needs only half the gap. The triangle inequality proves necessity,
and the first qualifying size becomes 85. The [rational checks](test_fixed_window.py)
enclose sinc(1/√m) by alternating Taylor sums through degrees 8 and 10
at both boundaries and all smaller sizes n ≥ 2. These counts refer to
blocks in the reduced model, with bounded, potentially correlated error.
They do not establish thresholds for independent noise or later turns.

## A stationary fraction

[FrozenGroup.lean](FrozenGroup.lean) replaces the single block by a
specified group S of k blocks, 0 < k < n. Set m = (n−k)/k. The same
threshold Δₘ(T) applies through T ≤ π√m/2. The upper comparison uses
the common critical launch. The membership labels do not enter the formula.

* Necessity. The k centered cosines each contribute 2−C. Cauchy on the
  remaining n−k gives m V ≥ (2−C)². This works even if at every time
  one chooses a different subset of k indices whose cosines are 1.
* Attainment. Keep S fixed at zero. The other blocks follow a common
  angle with a′ = √(n/(n−k)) C. Its global trace is
  2/(1+m sin²(t/√m)). Scaling both counts equally preserves the trace.
  In particular, the trace of this family cannot identify total size.
* At any time, including after the comparison turn, a reading y with
  absolute error at most ε implies k/n ≤ (y+ε)/2 for the fraction at
  cosine 1 at that instant. This weaker statement uses only cosine bounds.

At T = 1 and ε = 0.001, 59 of 10,000 blocks can stay at zero while
the entire reference trace fits. The gap is about 0.000989365. For
60 blocks the necessary gap is about 0.001006238. This excludes every
larger group as well, since it would contain a subset of 60. Both
boundary cases are before their respective first turns. Exact rational
Taylor enclosures in [test_fixed_window.py](test_fixed_window.py)
check the numerical comparisons separately from Lean. The result
concerns exact stationarity at the launch angle. A small nonzero motion
requires a different tolerance model.
