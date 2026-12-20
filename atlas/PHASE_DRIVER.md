# A reversible two-coordinate driver for hidden topology

The [pulse model](PHASE_WORD_FLOW.md) takes a two-sided binary sequence
as input. One fixed update on a pair of real numbers can now drive it.
The update uses only the current state. All sequence-specific information
is in the initial condition.

Write C(x) = max(−1, min(1, 3x)) and K(x) = (17x − 15C(x))/4.
For state (previous value, current value) use

    F(u,v) = (v, K(v) − u)
    F⁻¹(u,v) = (K(u) − v, u).

Both maps are continuous. Swapping the two coordinates turns the forward
law into the backward law. This is a discrete-time model. Within each
step the observed points follow the continuously differentiable pulse
interpolation, using the sign of the current value.

## How any itinerary arises

For prescribed signs bₙ ∈ {−1,+1}, choose

    xₙ = bₙ + Σ_{j≥1} 4^(−j) (bₙ₋ⱼ + bₙ₊ⱼ).

The tail has magnitude at most 2/3, so 1/3 ≤ |xₙ| ≤ 5/3 and C(xₙ) = bₙ.
Shifting the two convergent series gives F(xₙ₋₁,xₙ) = (xₙ,xₙ₊₁).
Starting at (x₋₁,x₀) and iterating in either direction recovers the signs.
Among bounded trajectories with this prescribed saturated output, the
trajectory is unique. The sign alone need not specify a general trajectory
outside this coding region.

[PhaseOrbitLaw.lean](PhaseOrbitLaw.lean) checks convergence, bounds and
recurrence. [PhaseDriver.lean](PhaseDriver.lean) checks the global inverse,
time reversal, iteration, sign recovery and uniqueness. Readout error
strictly below 1/3 is safe at a single coded state. Repeated errors in
the evolving state have no such guarantee.

## The precision price of a delayed difference

Compare the all-negative itinerary with one having just a single
positive sign at N ≥ 0. [PhaseFuture.lean](PhaseFuture.lean) proves

* The two initial states are exactly 2·4^(−N) apart in maximum norm.
* The complete labelled point trajectories agree at every real time t < N.
* At time N + 1/2 and window radius 3/4, the first configuration has
  the chosen positive-dimensional hole and the second lacks it.
* The single-label group counts agree for all times, sizes and radii,
  including after the trajectories diverge.

For N = 40 the hidden separation is 2^(−79). Each additional pulse
of delay divides the separation by four. The pair of real coordinates
can encode infinitely many independent choices only with unbounded
precision. This distinguishes the number of state variables from the
precision needed to specify them, and from the number of coordinates
of the observed point configuration. The construction provides no
finite-memory machine with unlimited storage or proposed force law
for a physical fluid.

Run `sh atlas/check-phase-orbit-law.sh`, `sh atlas/check-phase-driver.sh`,
`sh atlas/check-phase-future.sh` and `sh atlas/check-tests.sh` from the root.
Independent tests use exact rational arithmetic for every sign pattern of
period up to six and single changes delayed by up to 100 steps.
