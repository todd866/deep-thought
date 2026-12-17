# Exact prediction and finite precision separate at small viscosity

Take the [finite array of continuous line probes](FLUID_PROBE.md) on
the periodic three-torus. Fix any nonempty finite set of distinct x
positions in advance. Record the y-average of transverse velocity W
at those positions throughout physical time [0,1]. Forecast one of the
same readings at t = 2.

For every sufficiently small viscosity ν > 0 there are two smooth
unforced Navier–Stokes flows with opposite transverse velocities.
Every recorded value on [0,1] has magnitude ≤ ε(ν), where ε is smaller
than every fixed positive power of ν as ν tends to zero. The forecast
values tend to +1 and −1. Pointwise kinetic energy densities agree.
The initial data of each branch converge in every fixed Cᵏ norm to
smooth data as ν decreases. The branches have different limits.

Consequently any deterministic forecast from readings with uniform
error allowance νᵖ, for any fixed p > 0, incurs worst-case error at
least 1−o(1). Both records admit the identical reported history zero.
This is a small-viscosity family with tuned initial data. It is not
exact ambiguity at positive viscosity or a bound for a specified
laboratory viscosity.

## Derivation

Set V(y) = π sin y and use velocity (exp(−νt)V(y), 0, W(t,x,y))
with constant pressure. The shear solves the heat equation and W obeys

    W_t + exp(−νt) V W_x = ν ΔW.

This is an exact reduction since there is no z dependence. Smooth
periodic data give global smooth solutions to this linear parabolic
equation. Negating W preserves the equation. There is no feedback
from W into V. For calculation only, set

    s = (1−exp(−νt))/ν,    ds/dt = 1−νs,
    L = ∂ₛ + V ∂ₓ,         D = sL + Δ.

For W(t) = w(s(t)) the physical residual is exactly (L−νD)w.
Use s in [0,2]. Choose smooth target traces g vanishing through s=1
and equal to one on [3/2,2] at the forecast probe. Since s(t) ≤ t
and s(2) tends to 2, neither the zero interval nor the forecast is
lost in this change of variable.

Let P denote the line probes on the whole s interval. Work on
restrictions of smooth functions defined on a neighbourhood of the
closed interval. The [Euler construction](FLUID_PROBE.md) provides
w₀ with Lw₀ = 0 and Pw₀ = g. Indeed any smooth trace vector on this
interval extends with a smooth cutoff to a compactly supported one.
For any smooth forcing f, solve Lp = f by integration along shear
characteristics. Subtract a homogeneous Euler solution with trace Pp.
The result has source f and zero probe trace.

Apply this step recursively to obtain Lwⱼ = Dwⱼ₋₁ and Pwⱼ = 0 for j ≥ 1.
For each finite N the polynomial U_N = Σ_{j=0}^N νʲ wⱼ has

    P U_N = g,        (L−νD)U_N = −ν^(N+1) D w_N.

Start the exact viscous solution at U_N(0). Its difference from
U_N(s(t)) starts at zero. The scalar maximum principle bounds the
absolute difference through t=2 by 2ν^(N+1) ‖Dw_N‖∞. Normalised
averages inherit this bound.

## One family for all powers

Choose positive thresholds η_N decreasing to zero at least geometrically.
For each N ≥ 1 choose η_N small enough that for all 0 < ν ≤ η_N,

    2ν ‖Dw_N‖∞ ≤ 1,       ‖U_N(0)−w₀(0)‖_{Cᴺ} ≤ 1/N.

Both conditions hold for sufficiently small ν at each finite N.
Use that N on (η_{N+1},η_N]. The error is ≤ νᴺ and N tends to
infinity. This diagonal construction needs no uniform estimate on the
Euler inverse and gives no explicit rate for η_N, no exponential bound
and no smooth dependence on viscosity.

## Exact-data control

For fixed ν > 0 the readings are analytic at positive times. One
can apply [Dong and Zhang on time analyticity](https://arxiv.org/abs/1907.01687)
to the periodic extension after viscosity rescaling (space unchanged,
time νt, velocity divided by ν). The extension is a bounded classical
mild solution on each finite window, with zero pressure gradient.
Uniform time-derivative estimates permit averaging. Thus identical
exact readings on an open past interval would agree at t=2. This
distinguishes instability from nonuniqueness in the measured record.

[ViscousEcho.lean](ViscousEcho.lean) checks the silent lift, all finite
cancellation orders under the two surjectivity hypotheses, the scalar
time substitution and the two-sign decision bound. The PDE reduction,
construction of the lifts, maximum principle and diagonal argument are
on paper. This is a laminar control for experiments on turbulence.
