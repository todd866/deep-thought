# Continuous monitoring can miss a smooth future pulse

Fix any finite set of distinct x positions on the 2π-periodic three-torus.
At each position record the y-average of the transverse velocity W at
**every real time**. For any prescribed real smooth compactly supported
time trace at each probe there is a single globally smooth unforced
Euler solution realising all these traces. The background shear is
fixed in advance. The initial transverse field depends on the probes
and traces. The statement does not require a single pair to fool every
possible probe placement.

In particular, prescribe pulses supported on [0,1] and positive throughout
(0,1), then negate the transverse field. Both flows have identical
continuous records for the entire past through zero, identical pointwise
kinetic energy densities for all time and opposite readings immediately
after zero. Nothing enters from outside. This strengthens the
[integer sampling example](SHEAR_ECHO.md) by changing spatial access.
It fixes finitely many x positions instead of retaining the whole profile.

## Construction

Take V(y) = π sin y. With constant pressure, the velocity

    (V(y), 0, W₀(x − t V(y),y))

is divergence-free. The transverse transport equation cancels exactly,
and translation at fixed y is reversible. Only the rising half
−π/2 < y < π/2 will carry W₀. Write the target at probe p as

    fₚ(t) = (1/2π) ∫ Fₚ(ω) exp(−itω) dω.

Choose smooth h equal to one on [−1,1] and zero outside [−2,2].
Use χ₁ = h and, for N = 2,4,8,…, χ_N(ω) = h(ω/N) − h(2ω/N).
Their sum telescopes to one. For N > 1 the support lies in
N/2 ≤ |ω| ≤ 2N.

For m probes let zₚ = exp(ixₚ). Use the polynomial

    Pₚ,N(z) = (z/zₚ)^N ∏_{q≠p} (z−z_q)/(zₚ−z_q)
            = Σ_{k=N}^{N+m−1} cₚ,N,k z^k.

It is one at probe p and zero at every other probe. Its coefficients
are bounded independently of N for these fixed distinct positions.
For each p,N,k add to W₀ the real part of

    cₚ,N,k exp(ikx) k V′(y) χ_N(kV(y)) Fₚ(kV(y))

on the rising half, extended by zero elsewhere. Since k ≥ N the support
has |V| ≤ 2 < π. The extension vanishes near both endpoints.

Transport replaces x by x−tV(y). In the y-average substitute ω=kV(y).
The Jacobian cancels the factor kV′, and the integration interval
[−kπ,kπ] contains the whole band. Summing k evaluates Pₚ,N at the
sensor, so only its own target survives. Summing N gives Fourier
inversion, including the factor 1/(2π) from the sensor average.

For any fixed derivative order, chain and product rules contribute
at most polynomial factors in N, uniformly on compact time intervals.
Every derivative of Fₚ decays faster than any inverse power by integration
by parts. On the support for N > 1 this beats every polynomial in N.
There are at most m² terms per band. Thus the differentiated series
converges absolutely and uniformly there, justifying all operations.
The resulting initial data are smooth with finite energy on the torus.

## Limits and controls

With finitely many x harmonics and bounded V, the probe trace extends
to an entire function of complex time by integrating finite sums of
exponentials. Agreement on any open past interval forces full agreement.
Even without a cutoff, observing every x separates those harmonics and
gives the same conclusion for the averaged profile, mode by mode.
The hidden pulse needs arbitrarily high harmonics and incomplete spatial
access. Smoothness alone permits it. Increasing the number of sensors
or moving them close together may increase the cost of interpolation.

This is a laminar, inviscid control. It proves neither turbulent
singularity formation nor a loss of uniqueness for full initial data.
It uses ordinary fluid time and assumes exact, spatially averaged probes.

[FluidProbe.lean](FluidProbe.lean) checks the interpolation identities,
frequency substitution and telescoping. [Quadrature tests](test_fluid_probe.py)
compare direct fluid averages with independent frequency integration
at three probes using a compact spectral test band. They do not test
a time-compact pulse with a finite band. The smooth infinite series and
its interpretation as Euler flow are established on paper.
