# When a measured past has two smooth futures

Let H be the entire available record at a cut and F a specified future
reading. An exact predictor exists on the attainable records precisely
when F is constant on each set of states with equal H. This tests
determinacy before imposing any algorithm or precision limit. A split
means different full states agree under observation. It does not give
two classical continuations of the same full initial data.

## Reversible fluid control

On the channel T × ℝ × T with coordinates (x,y,z), take constant
pressure and velocity

    uₐ(t,x,y,z) = (a f(t−y), 1, 0),       a = ±1,

where f(s) = exp(−1/s − 1/(1−s)) inside (0,1) and zero outside.
This smooth pulse is flat at both ends. Divergence vanishes. The only
nonconstant velocity component satisfies ∂ₜu₁ + ∂ᵧu₁ = 0, exactly the
incompressible Euler momentum equation here. Translation is invertible.
The uniform background has infinite total energy on this channel.
The perturbation has finite energy.

Observe all velocity components throughout y ≥ 0 at every t ≤ 0.
Also observe kinetic energy density everywhere. The two records agree
exactly. At y = 0 the transverse readings have opposite signs at
**every** 0 < t < 1. Even all derivatives at the cut agree there.
No detector precision issue is needed. For a specified horizon t the
single signed reading at y = −t at the cut gives the answer exactly.
The pair also agrees on every short future interval ending before the
cut. The cut is the onset of disagreement for this pair, not an
observer-independent transition in the fluid.

[ShearRecord.lean](ShearRecord.lean) checks smoothness of the pulse,
inverse translation, scalar transport with derivatives, agreement,
opposite signs, impossibility of prediction and recovery upstream.
The reduction of vector Euler to transport is on paper. Time here is
the ordinary fluid parameter. No derivation of emergent time is assumed.

## Viscous control with finite observations

For any viscosity ν > 0 on the 2π-periodic three-torus consider

    u(t,x,y,z) = (Σⱼ cⱼ exp(−ν j²t) cos(jy), 0, 0).

The nonlinear term vanishes and the heat equation gives smooth
unforced Navier–Stokes solutions for t ≥ 0. At y = 0 take any N
distinct past sample times and one later time. Use j = 1,…,N+1.
The square evaluation matrix is invertible. A nonzero combination
of k distinct real exponentials has at most k−1 distinct zeros:
divide out one exponential, differentiate and use Rolle's theorem
inductively, handling a constant separately. Hence we can prescribe
zero at every sample and +1 at the later time. Negate the solution
for −1 with identical kinetic energy density everywhere. This proof
is on paper. Continuous exact observation of this analytic trace on
an open time interval would distinguish the two solutions.

## What turbulence would have to add

Both examples are laminar. Neither addresses the [classical smoothness
problem](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf).
A turbulence-specific test must hold the instrument, forecast horizon,
admissible states and accuracy fixed. Compare the spread of compatible
future readings against these transport and sampling controls. A pair
of indistinguishable records establishes nonuniqueness for the observer.
Large error growth from merely close records tests conditioning instead.
