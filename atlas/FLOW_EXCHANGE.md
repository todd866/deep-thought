# A three-way readout of conservative energy exchange

Consider a periodic, ideal incompressible fluid with velocity

    (sin y, 0, W),   W = cos X + b sin X sin y,   X = x − t sin y.

Divergence vanishes by coordinate independence. The first two components
are stationary along the flow. The last obeys W_t + sin y W_x = 0, so
constant pressure works. Lean checks this scalar evolution and the
following identities. This is an exact Euler example with limited
spatial dependence, not developed turbulence.

At t = 0 write s = sin x, c = cos x, v = sin y. The vertical velocity
splits into a low mode c (wavenumber 1) and a higher component bsv
(wavenumber √2). The rate is v(s − bcv). For an orthogonal band P
the derivative of half the squared projected norm is ⟨PW,W_t⟩.
Taking the spatial mean of each component times the rate gives

    low energy rate = −b/4,   high energy rate = b/4.

Lean computes four quarter turns on each axis starting at arbitrary
phases. Averaging over the starting phases yields the same spatial mean.
The exact flow is a translation in x at fixed y, hence conserves the
total integrated kinetic energy for all times. This transfer is an
instantaneous exchange, not a claim of sustained flux across scales.

## A classical detector

At a common point draw three conditionally independent ±1 signs with
means v, s and bsv, respectively (|b| ≤ 1). These are the advecting
speed, negative low-mode derivative, and high-mode velocity at t = 0.
The three channels require this known decomposition. For signs r,t,u
the averaged joint probability is

    (1 + r t u b/4)/8.

Every pair has all four outcomes equally likely. The product expectation
is b/4. At b = ±1 the positive-product probability is 5/8 or 3/8.
Twice the [reference contrast](FLOW_CONTRAST.md) recovers the transfer
directly. A classical sign counter suffices. The signs are a designed
measurement of the flow. No intrinsic random bits in the fluid are assumed.

## Which contradiction is available?

The theorem noCharge rules out a universal positive lower bound on net
kinetic energy loss proportional to the absolute exchange in this model.
It says nothing about the energetic cost of building or resetting the
detector. A reversible classical system already admits a hidden third-order
signal. Neither a heat cost per interaction nor quantum coherence follows.

A separate experimental null for a constant-density Newtonian fluid
with periodic boundaries is the kinetic energy balance per unit mass
dE/dt = input − ν⟨|∇u|²⟩. A real test must bound boundary work, unresolved
gradients, storage and measurement errors before interpreting residuals.
In a [helium comparison](https://pure.manchester.ac.uk/ws/portalfiles/portal/214034115/Salort_2021_New_J._Phys._23_063005.pdf#page=3),
Salort et al. reported extra small-scale energy in the superfluid in
some conditions. That spectral comparison is distinct from measuring
an energy-balance residual or entanglement.

Run atlas/check-flow-exchange.sh for eight Lean theorems and axiom audit.
