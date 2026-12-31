# How many waves does a fluid need near breakdown?

[Lean lemmas](ViscosityEdge.lean) · [Reproduce](#reproduce) · [Smooth control](VISCOUS_FORECAST.md)

Run the same experiment at several viscosities. Keep the initial velocity,
applied force, box and deadline fixed. Suppose one run loses smoothness
by the deadline. How complicated do the smooth runs become as we lower
the viscosity towards the first failure from above?

**Even an observer allowed to pick the best Fourier waves after seeing
the flow needs an unbounded number of them.** At peak enstrophy, keeping
half of it costs at least a constant times the logarithm of the inverse
relative gap in viscosity. The estimate also applies to observers who
change their choice of waves throughout the run.

This counts spatial Fourier wavevectors. A single shrinking shape can
occupy many waves. The count alone cannot tell us how many independent
choices the fluid makes. The last section quantifies that distinction
using a proposed blow-up profile.

## Which breakdown result would supply the example?

* [OpenAI, Corollary 10.6](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=125)
  gives a smooth periodic force and zero initial velocity, with unbounded
  velocity approaching time one. Choose **one** instance at viscosity
  one and hold its force fixed for every comparison. See also the
  [released Lean package](https://github.com/openai/NavierStokesAndEuler).
* [Alpöge and Buckmaster, Theorem 1.1](https://github.com/tristanbuckmaster/navier-stokes/blob/main/paper/finite-time-blow-up-navier-stokes.pdf)
  would give an **unforced** example from smooth periodic data given
  a nonzero periodic similarity profile. Again freeze one datum.
  Their [repository](https://github.com/tristanbuckmaster/navier-stokes)
  says the numerical certificate and interval calculation establishing
  the profile are outside that release. Their
  [Lean statement guide](https://github.com/tristanbuckmaster/navier-stokes/blob/main/lean/README.md)
  distinguishes the formal breakdown conclusions from the paper's rates
  and profile convergence. We use the latter only in the last section.

The argument below assumes a breakdown witness. It does not check either
external proof. It uses standard stability estimates. For related work,
see [Tao, Section 5](https://arxiv.org/pdf/1108.1165#page=27)
and [Burczak and Zajączkowski](https://arxiv.org/abs/1409.3485).
No priority claim is intended.

## Statement

Work on the unit three-torus with normalised volume, smooth periodic
pressure, fixed smooth divergence-free initial velocity and fixed smooth
force defined beyond a finite deadline H. In dimensionless units let

    ∂ₜu + (u·∇)u + ∇p = νΔu + f,     div u = 0.

Write T(ν) for the maximal smooth lifespan. Suppose T(a) ≤ H for
some a > 0. Then there is a **largest** viscosity ν★ for which
T(ν★) ≤ H. All ν > ν★ are smooth through H. This statement leaves
the set below ν★ unrestricted.

Set τ = T(ν★), δ = (ν−ν★)/ν★, 0 < δ ≤ 1. In the smooth run at ν write

    z(t) = ‖∇u(t)‖₂²,      Z = max on [0,τ] of z(t),
    I = ∫₀^τ z(t)² dt.

Use the convention that enstrophy is z, without a factor of one half.
Let Nθ(t) be the fewest Fourier wavevectors carrying a fraction θ of
z(t), for any fixed 0 < θ < 1. Count opposite wavevectors separately,
with all three velocity components together. Set Nθ = 0 when z = 0.

For sufficiently small δ, at any time tₚ of maximum z on [0,τ],

    I ≥ c log(1/δ),      Z ≥ c′ log(1/δ),
    Nθ(tₚ) ≥ cθ log(1/δ),      ∫₀^τ z(t) Nθ(t) dt ≥ c′θ log(1/δ).

All constants are positive and independent of δ. No matching upper
bound or numerical critical viscosity follows. The peak over [0,H]
obeys the same mode bound. No single common sampling time is asserted.

## Proof

### 1. The last failing viscosity exists

The periodic H¹ local theory gives continuation while the H¹ norm is
bounded, persistence of smoothness and continuous dependence on smooth
data and force on compact regular intervals. Viscosity dependence near
a positive value also follows by passing to viscosity one with
v(s) = u(s/ν)/ν and force f(s/ν)/ν², leaving a short margin after H.
Thus smoothness through H is open. Failure **by** H includes T = H.

Write D = ‖Δu‖₂². Testing against −Δu gives, with a universal
constant C on this torus,

    z′ + νD ≤ C ν⁻³ z³ + C ν⁻¹ ‖f‖₂².                     (1)

Indeed a spatially constant transport velocity contributes zero. Use
the mean-free velocity in L⁶ and ∇u in L³, so the nonlinear term is
bounded by C z^(3/4) D^(3/4). Apply Young's inequality. While z ≤ z(0)+1
the right hand side integrates to less than one on [0,H] for sufficiently
large ν. A first crossing is impossible. The energy estimate bounds the
mean too. Hence the failing viscosities in [a,∞) form a nonempty closed
bounded set and contain their supremum.

### 2. A nearby smooth run must pull away

Constants below can depend on the experiment and ν★. For ν in
[ν★,2ν★], the velocity energy estimate gives uniform bounds on
sup ‖u‖₂ and ∫z up to τ for the smooth runs. Integrating (1) gives

    ∫₀^τ D ≤ C(1+Z²)                                      (2)

since z³ ≤ Z² z. Let w = u★−u on [0,τ), with y = ‖∇w‖₂².
The spatial means agree since the two runs have identical data and
force. The difference equation has diffusion ν★Δw, residual
(ν★−ν)Δu and transports u·∇w, w·∇u, w·∇w. Testing against −Δw yields

    y′ ≤ C(z²+y²)y + C δ² D.                              (3)

For the first transport use ‖u−mean u‖₆ ≤ C√z and
‖∇w‖₃ ≤ C y^(1/4) ‖Δw‖₂^(1/2). For the second use the mean-zero
Agmon inequality ‖w‖∞ ≤ C y^(1/4) ‖Δw‖₂^(1/2). For the third repeat
the first estimate with w. Young's inequality absorbs the Δw terms.

The critical solution loses H¹ control and u stays smooth. Hence y,
initially zero, reaches one before τ. Up to its first such time,
∫y² ≤ H and ∫z² ≤ Z∫z ≤ CZ. Grönwall in (3) and (2) give

    1 ≤ A δ² (1+Z²) exp(BZ),
    2 log(1/δ) ≤ log A + (B+2) Z.                          (4)

For the history estimate, (1) also gives
(d/dt) log(1+z) ≤ C(1+z²). Thus 1+Z ≤ C exp(CI).
Using ∫z² = I directly in (3), and (2) again, gives
1 ≤ A′ δ² exp(B′I), proving the claimed bound on I.

### 3. Why a few very short waves cannot carry it all

For a nonzero wavevector k put q = 2π|k|. After projecting off pressure
the nonlinear term is a divergence of u⊗u. Each tensor Fourier
coefficient has norm at most ‖u‖₂² ≤ E. Write F = sup ‖f‖₂.
The heat kernel at k integrates to at most 1/(νq²), so Duhamel gives

    q |û(t,k)| ≤ q |û(0,k)| + q(qE+F)/(νq²)
               ≤ ‖∇u(0)‖₂ + (E+F)/ν★ ≤ M.                (5)

Take M positive. Parseval now gives θ z(t) ≤ M² Nθ(t), even for
an adaptive choice. Evaluate at the peak, or multiply by z and
integrate to obtain the history bound. Together (4) and (5) imply
that a budget of n modes at the peak requires

    δ ≥ A^(−1/2) exp(−(B+2)M² n/(2θ)).

This necessary bound is specific to the given flow family and norm.
It does not price algorithms or imply a count of independent bits.

## What the Alpöge–Buckmaster profile would add

Here hold viscosity at one and approach a singular time **within one
run**. Assume the periodic estimate (1.7) in the paper. Take a fixed
smooth cutoff χ supported inside B(0,1/16), equal to one near zero.
Measure g = χ∇u. Writing ℓ = √(T−t) and s = log(T/(T−t)), we have

    g(x) = χ(x) ℓ⁻² Gₛ(x/ℓ) + o(ℓ⁻¹ᐟ²) in L²,    Gₛ = ∇W(s,·).

The gradients Gₛ are precompact in L² by periodicity up to isometry,
smoothness and uniform spatial decay. Their norms are bounded away
from zero. Thus ‖g‖₂ is comparable to ℓ⁻¹ᐟ². The local cutoff matters
because (1.7) gives profile convergence on a ball.

**At any fixed retained fraction θ between zero and one, the fewest
Fourier wavevectors for g scale as Θ(ℓ⁻³) = Θ((T−t)⁻³ᐟ²).**

* Lower bound. Choose R fixed so that outside the ball of radius Rℓ
  the L² norm of g is at most ε‖g‖₂, with ε < √θ. This follows from
  uniform tightness of the profiles and the small remainder. In the
  ball of volume V, each Fourier coefficient of the restricted field
  has norm at most √V ‖g‖₂ by Cauchy–Schwarz. Orthogonal projection
  of the remaining tail costs at most ε‖g‖₂. Capturing the target
  fraction with n modes requires √θ ≤ √(nV)+ε.
* Upper bound. Approximate the compact closure of the gradients to
  any fixed small L² tolerance by finitely many smooth compactly
  supported templates. Rescale one to ℓ⁻² times its value at x/ℓ.
  At sufficiently small ℓ its support fits where χ = 1. Its gradient
  norm is O(ℓ⁻³ᐟ²), uniformly across the finite list. By Parseval
  its Fourier tail beyond K/ℓ has norm O(ℓ⁻¹ᐟ²/K). Choose the tolerance
  small and then K large enough that the total relative error is
  below √(1−θ). The ball of frequencies contains O(ℓ⁻³) wavevectors.

Reducing the remaining time by a factor of four multiplies the
characteristic count by eight, up to bounded factors. Yet the same
finite list of rescaled shapes achieves any fixed relative L² accuracy
once scale and centre are supplied. This is a representation effect.
It does not establish how much information a predictor needs to find
the centre, scale and shape, or why a typical turbulent flow would
approach the profile.

## Reproduce

Run from the repository root with a built Mathlib checkout.

    sh atlas/check-viscosity-edge.sh /path/to/mathlib4

Checked with Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
The seven declarations in [ViscosityEdge.lean](ViscosityEdge.lean)
check the maximum argument given closedness and boundedness, the cubic
bound, both logarithmic reductions, the single-mode arithmetic, the
finite mode budget and the concentration inequality. The PDE estimates,
profile argument and external breakdown inputs remain outside this
Lean check.
