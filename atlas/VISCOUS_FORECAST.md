# What becomes hard to predict as viscosity falls?

[Lean lemmas](ViscousForecast.lean) · [Numerical and rational checks](check_viscous_forecast.py) · [Reproduce](#reproduce)

A camera sees a velocity field averaged along one direction. Its
entire first picture is blank. It also knows the initial energy in
every Fourier mode. How many extra bits guarantee an accurate picture
one time unit later?

For the unforced periodic shear below, the worst-case answer at fixed
root mean square error 1/16 is

    bits = Θ(1/√ν)     as viscosity ν decreases to zero.

There are matching upper and lower bounds. The upper bound allows
any smooth initial signal in the stated energy ball. The lower bound
uses smooth waves with identical power spectra. A sharper calculation
for those particular waves gives about **0.74524/√ν** independently
selectable signs above a specified transfer threshold. Reducing ν by
a factor of 100 asymptotically multiplies this count by ten. The bit
bounds give the same exponent, without an exact leading constant.

This is a laminar control for the turbulence question. **Every flow
here stays smooth.** The unbounded quantity is the worst-case memory
needed for a forecast across a family of initial conditions and
viscosities. Nothing diverges at a finite time in any one solution.
The [Navier–Stokes regularity question](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf)
concerns smooth data at a fixed positive viscosity. No conclusion
about its resolution or a universal turbulence exponent follows.

## What the camera misses

Use dimensionless coordinates of period 2π. All integrals defining
averages and norms use normalised volume. Set

    u = (0, e^(−νt) sin x, w(t,x,y)),     pressure constant.

The equations reduce exactly to

    wₜ + e^(−νt) sin x · wᵧ = ν(wₓₓ+wᵧᵧ).

The velocity is divergence free. The second component solves the
heat equation and the last is a transported scalar. A smooth initial
signal stays smooth by the linear parabolic equation on the torus.
At zero viscosity it is translated in y by t sin x. The shear is
essential. With no transport, zero initial x-average would stay zero.

The camera sees the x-average of w. Assume zero y-mean, initial
mean-square w at most one and a known shear and viscosity. The encoder
may inspect the complete initial condition. The decoder gets the
initial camera picture, component Fourier powers and a message with
at most 2^b possible values. The error is in the y profile at t = 1.
Computation and sensor precision are unrestricted. This measures
information, without a cost model for acquiring it.

## A packet that comes into focus

For positive integer j start with the complex coefficient

    fⱼ(0,x) = (cos²x + i sin x/j) exp(i j sin x)
            = ∂ₓ[cos x exp(i j sin x)] / (i j).

Its x-average is exactly zero. Its modulus is at most one. In the
inviscid flow the phase becomes j(1−t)sin x, so the x-average at time
one is 1/2. The travelling phases that cancel initially align then.

Put m such waves in the initial data, independently choosing signs σⱼ.

    w(0,x,y) = √(2/m) Σⱼ σⱼ Re[exp(i j y) fⱼ(0,x)].

Distinct y frequencies are orthogonal. All choices have mean-square
at most one, the same initial picture, the same entire component
power spectrum and the same y-averaged energy and viscous dissipation
at each x. Even the later component powers agree because each y
frequency evolves separately. The initial cross-correlations with
the shear are not included among the observations.

Write Fⱼ(ν) for the x-average of fⱼ at time one. The coefficient obeys

    fₜ = ν(fₓₓ−j² f) − i j e^(−νt) sin x · f.

Reflection in x gives the conjugate solution, so Fⱼ is real. The
imaginary multiplication drops out of the energy estimate. Multiplying
by the conjugate, integrating and taking real parts gives contraction
of the L² norm by at least the factor exp(−ν j² t). An additive error
in this equation contributes at most its time-integrated L² norm by
the same estimate.

Insert the inviscid solution g with phase j(1−t)sin x. For its amplitude
a = cos²x + i sin x/j we have |a| ≤ 1, |a′| ≤ 2 and |a″| ≤ 3. Thus

    |gₓₓ| ≤ 3 + 5 j(1−t) + j²(1−t)².

The change in shear contributes at most νjt since 1−exp(−νt) ≤ νt.
With identical initial data the integrated residual bounds

    |Fⱼ(ν) − 1/2| ≤ ν(3 + 3j + 4j²/3) ≤ (22/3)ν j².

Consequently νj² ≤ 1/32 guarantees Fⱼ > 1/4. Conversely
|Fⱼ| ≤ exp(−ν j²). The following prediction bounds only need these
two inequalities.

## Information needed for a fixed accuracy

Choose m = floor(1/√(32ν)) ≥ 1. The orthonormal √2 cos(jy)
coefficients of the target are σⱼ Fⱼ/√m. Round each forecast
coefficient to a sign with a fixed rule for ties. A wrong sign costs
at least 1/(16m) in squared error. Hence a successful message can
cover at most a Hamming ball of radius r = floor(m/16) among the
possible sign words.

Let V be the number of words in that ball. Weight each binomial
term by 16^(m−i) to get V·16^(m−r) ≤ 17^m. Raising to the eighth
power gives V^8 ≤ 2^(3m), since 17^8 < 2^33. Covering all words
requires 2^m ≤ 2^b V, so **8b ≥ 5m**. This argument handles an
arbitrary decoder and tolerates a nonzero error independent of m.

For the other direction, put K = floor(2/√ν). For every admissible
initial signal the y frequencies above K have combined output norm
at most exp(−4) < 1/32 by orthogonality and contraction. The retained
2K real coefficients lie in the Euclidean unit ball. A maximal
1/32-separated set covers this ball. The disjoint balls of radius
1/64 around its centres fit inside a ball of radius 65/64, so there
are at most 65^(2K) centres. Sending the closest centre costs at most
14K bits and gives total error below 1/16. The encoder is allowed to
compute the forecast before compressing it.

## The sharper frequency count

Let λ = ν j². Uniformly for λ in any fixed bounded interval,

    Fⱼ(λ/j²) = M(λ) + O(j⁻²),
    M(λ) = averageₓ [ cos²x exp(−λ(1 + cos²x/3)) ].

Here is the correction responsible for the second-order error.
Remove the phase exp(i j S(t) sin x) where
S(t) = 1 − ∫₀ᵗ exp(−νs) ds. For the remaining amplitude A,

    Aₜ = −λ(1+S² cos²x)A
         + i(λ/j)S(2 cos x Aₓ − sin x A) + (λ/j²)Aₓₓ.

Take A₀ = cos²x exp(−λ[t + cos²x ∫₀ᵗ (1−s)² ds]). Choose A₁ by

    A₁(0,x) = i sin x,
    ∂ₜ A₁ = −λ(1+(1−t)² cos²x) A₁
             + i λ(1−t)(2 cos x ∂ₓ A₀ − sin x A₀).

These smooth functions and their first two spatial derivatives are
uniformly bounded on the compact parameter range and 0 ≤ t ≤ 1,
directly by the integrating factor. Since S = 1−t + O(j⁻²),
substitution of A₀+A₁/j leaves an O(j⁻²) residual and exact initial
data. Multiplying back by the phase preserves its norm. The contraction
estimate bounds the solution error. At t = 1 the remaining phase
has j S(1) = λ/(2j)+O(j⁻³). Both A₁ and i sin x A₀ are odd in x,
so neither first-order term contributes to the mean.

M decreases strictly from 1/2 to zero. Write λ* for its unique
crossing of 1/4. For ν j² outside [1/32, log 4] the elementary bounds
decide the threshold. In this interval the derivative of M is bounded
away from zero. A possible ambiguity in |Fⱼ| ≥ 1/4 is therefore
confined to |ν j²−λ*| = O(ν), or |j−√(λ*/ν)| = O(√ν). Thus

    #{j ≥ 1 : |Fⱼ(ν)| ≥ 1/4} = √(λ*/ν) + O(1).

Using the exact constant term of cos^(2k) x and odd and even Taylor
bounds for the exponential gives 0.5553877782983 < λ* < 0.5553877782987.
This coefficient belongs to this particular packet and threshold.

## What is supplied

This extends the [Euler echo](SHEAR_ECHO.md) and the
[instantaneous phase ambiguity](HIDDEN_STRESS.md) to a finite,
positive forecast time with viscosity and a uniform error tolerance.
The input spectrum broadens in the lower-bound family. Uniform control
of high derivatives of the initial data would change the question.
There is no transfer between y frequencies. The model tests how much
structure survives and is revealed, leaving the production of new
scales in turbulence open.

## Reproduce

    python3 -B atlas/check_viscous_forecast.py
    sh atlas/check-viscous-forecast.sh /path/to/mathlib4

The ten Lean lemmas check scalar identities, residual and sign-error
bounds given their analytic hypotheses, the Hamming volume, the bit
inequality given coverage and the size of the upper code. The PDE,
covering arguments and asymptotic expansion are written proofs.
The Python audit brackets the limiting root by rational arithmetic,
checks 128 Hamming bounds and compares two Fourier truncations and
step sizes for 18 parameter pairs. Those numerical solves illustrate
the formula. They do not certify the PDE estimates.

Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
AI-assisted derivation and verification. No empirical or priority claim.
