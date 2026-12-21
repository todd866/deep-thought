# A dephased qubit can remember after it stops keeping time

A single qubit with fixed positive dephasing and bounded transverse
drive can make only finitely many population changes above any fixed
contrast. Its population imbalance converges as time tends to infinity.
This holds even when the controller has an external clock, can change
both transverse controls, and can wait arbitrarily long between pulses.

There is no universal final reading. Switch off the transverse controls
and every initial diagonal state keeps its population forever. A static
bit can survive under the same noise that limits repeated rewriting.

## Model and bound

Write (x,y,z) for the Bloch vector, R = x²+y²+z² = 2 Tr(ρ²)−1 for its
squared length, and g > 0 for the decay rate of off-diagonal entries.
The Hamiltonian is (u X + h Y + d Z)/2 in units with ℏ = 1. Assume a
differentiable trajectory in the unit ball satisfying

    x' = h z − d y − g x
    y' = d x − u z − g y
    z' = u y − h x
    u² + h² ≤ U².

Here U ≥ 0 is fixed. No bound on longitudinal detuning d is needed.
The reading is z, an expectation. Counting random outcomes of repeated
projective measurements would change the question and the dynamics.

[Lean](PeakClock.lean) derives |z'| ≤ U and R' = −2g(R−z²). For every
interval [a,b] the theorem movement gives

    |z(b) − z(a)|³ ≤ (12 + 3U/g) [R(a) − R(b)].

Consequently n consecutive ticks of contrast at least δ > 0 require

    n δ³ ≤ (12 + 3U/g) [R(initial) − R(final)] ≤ 12 + 3U/g.

For example, with U = g there can be at most 15 changes of magnitude
at least one, regardless of elapsed time. The bound need not be sharp.
The theorem settles proves convergence of z by making all late pairs
of readings close as R approaches its infimum. It allows arbitrarily
many oscillations of vanishing contrast.

## Proof idea

Set K = 1 + U/(2g). The function F = R(K+z) − z³/3 satisfies

    F' = (R−z²) [z' − 2g(K+z)] ≤ 0.

The same argument works with −z. For an increasing change from x₀ to
x₁, both squared endpoint readings are bounded by the initial R₀.
Thus the integral of R₀−s² from x₀ to x₁ is at least (x₁−x₀)³/6.
The drop inequality for F bounds this integral above by
(K+x₁)(R₀−R₁). This is the algebra in chord. No monotonicity of the
intermediate path is required.

## Boundary cases

* For g = 0, a constant transverse drive can rotate a pure state forever.
* The [previous schedule](CLOCK_REPEAT.md) keeps its cumulative squared
  drive within a linear budget by waiting before stronger pulses. Its
  transverse peak grows without bound, precisely the assumption at issue.
* Fresh registers, pumping, measurement back-action and extra levels
  can alter the scalar decay law. This proof applies whenever that law
  and the reading bounds hold. It gives no universal lifetime for clocks.

Run atlas/check-peak-clock.sh to check the nine Lean theorems including
the Bloch reduction, interval inequality, tick bound and convergence.

Run python3 -B -m unittest atlas.test_peak_clock for numerical checks of
constant and switched X drives, pole waits and the zero-gap bypass.
