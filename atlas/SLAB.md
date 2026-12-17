# Fixed fluid states, continuous observation of half the box

Two fixed smooth initial fields work for every viscosity. In contrast to
the [finite array construction](VISCOUS_ECHO.md), the observer gets
every velocity component at every point in a region occupying 52.25%
of a periodic box. The cost is a spatial blind region. The mechanism
is ordinary transport across that region, without turbulence.

## Statement

Use dimensionless variables on the 2π-periodic three-torus, x in
[−π,π]. Observe |x| ≥ 3/2 at all times 0 ≤ t ≤ 1. At t=2 predict
the third component at (2,π/2,z) or its average over the patch
|x−2| ≤ 1/20, |y−π/2| ≤ 1/5 with arbitrary z.

For ν > 0, the following two unforced incompressible Navier–Stokes
solutions have identical kinetic energy densities everywhere. A common
reported velocity record is compatible with either solution at uniform
absolute error 2 exp(−1/(64ν)). Any forecast from that common record
has worst-case absolute error at least

* 1−702ν at the point,
* 311/400−702ν for the patch average.

At ν = 0.0001 the allowed record error is about 2.77 × 10⁻⁶⁸ and the
respective lower bounds are 0.9298 and 0.7073. These are analytic bounds,
not simulation output. Error means bounded deterministic perturbation
of the record. Independent repeated noise would be a different model.

## Exact flow

Let η be a smooth periodic cutoff between zero and one, equal to one
on |x| ≤ 1/5 and zero for |x| ≥ 1/4. Take constant pressure and

    u± = (exp(−νt) sin y, 0, ±W(t,x,y)),     W(0,x,y) = η(x) sin y,
    L W = 0,      L = ∂t + exp(−νt) sin y ∂x − ν(∂xx + ∂yy).

There is no z dependence. The first component solves the heat equation
and the third solves the displayed linear transport-diffusion equation.
These smooth mean-zero flows are globally regular by linear parabolic
theory and |W| ≤ 1 by comparison. The initial fields are independent of
ν. In the Euler limit W = η(x−t sin y) sin y, so the past record agrees
exactly and the point readings at t=2 are ±1.

## Exponentially small past

Unwrap the initially empty strip [1/4,2π−1/4]. For the distance d to
either specified end of the strip use the separate barrier

    E = exp(λ((1+νλ)t − d)),       λ = 1/(8ν).

Since the drift has magnitude at most one, LE/E = λ(1+νλ) ±
λ exp(−νt) sin y − νλ² ≥ 0. The sum of the two barriers dominates
both signs of W at the endpoints and initially. Parabolic comparison
bounds |W| by their sum. Each distance is at least 5/4 on the observed
region. Through t=1 the exponent is at most −1/(64ν). Report the exact
common first two components and zero for the third.

## Macroscopic future

Write r = x−t sin y on the lifted moving strip |r| ≤ 1/2, 0 ≤ t ≤ 2.
Here |Lr| ≤ 4ν by 1−exp(−νt) ≤ νt and |∇r|² ≤ 5. Set

    B = sin y − 25r² − 351νt.

Initially B ≤ W because η=1 within 1/5 and the penalty is at least
one outside. On the sides B ≤ −1. In the strip

    LB = ν sin y − 25(2r Lr − 2ν|∇r|²) − 351ν ≤ 0.

Comparison gives W ≥ B. At the forecast point r=0. On the patch,
sin y ≥ 49/50 and |r| ≤ 9/100, giving the stated patch bound.
For opposite target values the larger of the two errors of a common
guess is at least their half-separation.

## What this tests

At fixed positive viscosity the exact past traces at these same points
determine their future by [positive-time analyticity](https://arxiv.org/abs/1907.01687).
The estimate instead quantifies poor conditioning as viscosity decreases.
An observation of the signed initial velocity at (0,π/2,z) separates
the two states immediately. This is a control for information arriving
from an unobserved region. It supplies no evidence of a spacetime
singularity, turbulent blow-up or reversible motion at positive viscosity.

[Slab.lean](Slab.lean) checks seven scalar inequalities for the two
barriers and the forecast. The PDE reduction, derivative calculations
and comparison principle applications are on paper.
