# Same visible flow, opposite energy changes

[Lean](HiddenStress.lean) · [Exact Fourier check](check_hidden_stress.py) · [Reproduce](#reproduce)

Imagine looking down the length of a periodic box of fluid. At each
point in the picture you can measure the mean velocity, the mean kinetic
energy and the mean viscous dissipation along that line. You also have
the energy in **every** Fourier mode of the full flow, including the ones
too fine to see in the picture.

Can you tell whether the wave you see is about to gain or lose energy?

**No.** Two smooth solutions of the same unforced Navier–Stokes equations
agree on all those readings at the initial instant. In one, the visible
wave gains energy at rate 1/8. In the other it loses energy at rate 3/8.
An additional measurement of how two velocity components vary together
fixes the prediction. All numbers use the dimensionless units below.

The example scales. With m visible waves, the same initial record permits
all 2ᵐ combinations of growth and decay. Allow continuous phases and
the possible initial rates fill an entire m-dimensional box. The full
velocity field evolves deterministically in every case.

## One wave

Use a periodic box of side 2π in each coordinate, viscosity ν = 1/4
and a positive integer N. At time zero set

    u = (0, v, w)
    v = cos(Nx)
    w = cos y + σ sin(Nx + y),       σ = +1 or −1.

A bar denotes the normalised average over x. Both choices have

    v̄ = 0,     w̄ = cos y,     mean kinetic energy = (1 + cos² y)/2.

The sign flips one Fourier component without changing its power.
The x-averaged squared velocity gradient is also identical,
N² + 1/2 + sin² y. Multiplication by ν gives the averaged dissipation
here. For this shear the local quantities 2ν S:S and ν|∇u|² agree,
where S is the symmetric velocity gradient.

Only the relative phase has changed. In particular

    overline(v w) = σ sin y / 2.

This is also the covariance since v̄ = 0. The initial velocity of
the visible wave changes according to

    ∂ₜ w̄ = ν ∂ᵧᵧ w̄ − ∂ᵧ overline(v w)
          = (−1/4 − σ/2) cos y.

A cosine of amplitude C contributes C²/4 to mean kinetic energy.
At C = 1 the derivative is half the amplitude derivative.

| Hidden sign | Amplitude derivative | Visible energy derivative |
|---|---:|---:|
| −1 | +1/4 | +1/8 |
| +1 | −3/4 | −3/8 |

Any single estimate using the common record misses by at least 1/4
in one case. The midpoint −1/8 attains that error. Total energy
decreases in both flows. The visible mode can gain at the expense
of the others.

## Why these are smooth solutions

The field is independent of z and divergence free. Taking pressure
constant reduces the full equations to

    ∂ₜ v = ν ∂ₓₓ v,
    ∂ₜ w + v(x,t) ∂ᵧ w = ν (∂ₓₓ + ∂ᵧᵧ) w.

The first equation gives exponential decay of every x harmonic.
The second is a linear, uniformly parabolic equation with smooth
coefficients on a compact torus. Equivalently each of the finitely
many y harmonics evolves by the heat equation in x with a smooth
bounded complex potential −νj² − i j v. The heat semigroup is
contractive on each Sobolev space and multiplication by that potential
is bounded there on finite intervals. Duhamel iteration bounds the
nth correction by a constant times (C t)ⁿ/n!, giving smooth solutions
for all finite times. Averaging eliminates the x diffusion and gives
the displayed equation exactly.

This is a special shear with three velocity components, one zero, and
two spatial variables. It isolates a loss of predictive information
with no chaotic dynamics required. It makes no claim about finite-time
blow-up for general data in the [Clay problem](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf).

## Any number of independent choices

Choose m distinct positive carrier frequencies Nⱼ, for example
Nⱼ = (2m + 1)j. Sum over j = 1,…,m and set

    v = Σ cos(Nⱼ x)
    w = Σ [cos(jy)/j + sin(Nⱼ x + jy + φⱼ)].

Orthogonality in x kills every product between different carriers.
For W = Σ cos(jy)/j the recorded fields are

    v̄ = 0,  w̄ = W,
    overline(v²) = m/2,  overline(w²) = W² + m/2,
    overline(|∇u|²) = (W′)² + Σ (Nⱼ² + j²/2).

All component Fourier powers are also independent of the phases.
The omitted cross term is

    overline(v w) = (1/2) Σ sin(jy + φⱼ).

In the initial derivative of w̄ the cosine and sine coefficients of
mode j are −j/4 − j cos(φⱼ)/2 and j sin(φⱼ)/2. Together they recover
the phase modulo 2π. The visible mode starts with coefficients (1/j, 0),
so its energy rate is

    E′ⱼ = −1/8 − cos(φⱼ)/4.

The image of the hidden phase torus is exactly [−3/8, 1/8]ᵐ. Restrict
each phase to 0 or π. Any supplementary record sufficient to recover
all rates must distinguish at least 2ᵐ cases, and m sign bits suffice.
Even knowing the total visible energy derivative leaves many possibilities.
For even m, picking one growing and one shrinking member of each disjoint
pair gives 2^(m/2) possibilities with the same total rate.

There is no need to assign equal weights to individual points on the
torus. If the binary phases are chosen independently and fairly, the
missing sign word has m bits of uncertainty. If they are fixed in advance
and known, it has zero. The ambiguity of the observation map itself
requires no probability law. A thermodynamic entropy requires additional
physical assumptions.

## Limits and related work

Increasing m in this family increases the energy and dissipation budgets.
Moving carriers to arbitrarily large N at fixed amplitude costs order N²
in initial dissipation per carrier. For one wave with amplitudes a and b
on the hidden components, the stress amplitude is |ab|/2. If the mean
squared gradient is bounded by D, then N²(a²+b²)/2 ≤ D, so the stress
amplitude is at most D/(2N²). Scale separation alone gives no free
amplification. The result concerns the instantaneous derivative for this
specified observation. A resolved time history supplies extra information.

The missing stress is the familiar [closure problem in filtered fluid
equations](https://pmc.ncbi.nlm.nih.gov/articles/PMC6800707/). The
construction supplies a transparent example and an exact record bound.
No priority claim is made. [Bandak et al.](https://arxiv.org/abs/2401.13881)
investigate the separate question of whether thermal fluctuations can
affect macroscopic predictability using estimates and shell simulations.
Our continuum example contains no molecular noise.

## Reproduce

From the repository root with Python 3.9+ and a built Mathlib checkout,
run

    python3 -B atlas/check_hidden_stress.py
    sh atlas/check-hidden-stress.sh /path/to/mathlib4

The Python script uses integer Fourier convolution with a common scale.
It checks all binary patterns for one through eight modes and additional
phases with rational sine and cosine. It computes the stress and transport
independently. The six Lean theorems check the reduced rate algebra,
phase recovery, sharp lower bound on record size and worst-case error.
The PDE reduction, smoothness and general Fourier calculation are written
arguments. Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
AI-assisted derivation, implementation and verification.
