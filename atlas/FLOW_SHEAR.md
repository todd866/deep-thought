# A signed return without an energy cascade

The [paired pointer statistic](FLOW_CONTRAST.md) detects longitudinal
skewness. Its interpretation as interscale energy transfer requires
extra physics. Here is an explicit false positive, including the
numerical coefficient at one separation.

On the periodic cube of side 2π let velocity be (V(y,t),0,0), with

    V(y,t) = exp(−νt) sin y + b exp(−4νt) sin(2y),     b = ±1.

Divergence and nonlinear advection vanish pointwise. The remaining
scalar equation is the heat equation, verified in FlowShear.diffusion.
Thus constant pressure suffices for unforced incompressible Navier–Stokes.
Each Fourier mode decays by viscosity alone. At ν = 0 the shear is steady.

Take the centred longitudinal increment with displacement
(2π/3,2π/3,2π/3), length r = 2π/√3. At t = 0 the projection gives
cos y + b cos(2y). Eight equally spaced centres around the y circle,
starting at *any* phase, give

    mean of cubed increments                = 3b/4
    mean squared gradient                  = 5/2
    signed contrast at L = 2               = 3b/64.

These phase-independent averages also give the continuous spatial
means by averaging the starting phase over a period. The Lean statements
use the finite averages. For ν,t ≥ 0 the same L works throughout, and
the contrast decays as exp(−6νt). Both signs have the same dissipation.

Choose b = −1 and ν = 3/(8r). With mean dissipation ε = ν(5/2),
the third moment equals −4εr/5 exactly. This is a one-direction,
one-separation match at t = 0 in an anisotropic decaying shear. It
does not satisfy the inertial-range hypotheses of the four-fifths law
or reproduce its scale dependence. Even a perfect numerical match at
one point is insufficient evidence of a cascade.

## A matched control

Reflect only the x component of the displacement. The two transverse
endpoints stay fixed and the longitudinal projection reverses. For
any x-directed parallel shear independent of x, the paired contrasts
cancel exactly. A direction-independent statistic survives averaging.
This does not remove general anisotropy or cross terms when velocity
fields are superposed. For empirical use check several orientations
and scales and measure transfer independently.

Run atlas/check-flow-shear.sh at the repository root. The Lean file
checks the component identities and finite quadrature, with the
Navier–Stokes interpretation given above.
