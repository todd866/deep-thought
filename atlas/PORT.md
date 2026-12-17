# Can a timeless reversible coupling bound fluid speed?

Specify simultaneous admissible states. There is no step, clock, history
or preferred direction. On each real Fourier coordinate of a periodic
incompressible velocity field, relate two substrate coordinates (q,p)
to a fluid coefficient u and a hidden coefficient w by

    u = g q + h p,       w = h q − g p,       g² + h² = 1.

The map is its own inverse and preserves squared norm. This is algebraic
reversibility. We assume a uniform joint budget Σ(q²+p²) ≤ E across
admissible states. No evolution law has been used to establish that budget.

## The second channel matters

If both inputs are free, any fluid field of coefficient energy ≤ E
is allowed. Simply apply the same map to (u,0). Fine-scale suppression
in g alone buys nothing. Even an arbitrarily small fixed allowance
Σ p² ≤ ε² with 0 < ε² ≤ E admits every field of energy ≤ ε² by this
same inverse. A budget on the amount of leakage cannot replace a
restriction on its distribution across scales.

If p = 0, consider one velocity component at one point. With basis
values bᵢ there the reading is Σ bᵢ gᵢ qᵢ. Its exact squared gain on
a finite set of modes is Σ(bᵢ gᵢ)² by Cauchy–Schwarz and choosing q
proportional to the weights. For a freely varying second channel
pᵢ = λᵢ zᵢ with Σ(q²+z²) ≤ E, the squared gain instead sums
bᵢ²(gᵢ² + hᵢ²λᵢ²). This is a stronger, weighted budget when |λᵢ| ≤ 1.

## Three spatial dimensions

Use one representative of each nonzero ±k pair on the 2π torus,
two orthonormal transverse polarisations, and sine and cosine of k·x.
Use coefficient energy (twice the mean squared speed for a zero-mean
field). Give all four coordinates the same weights for each k.
Summing squared gains over the three Cartesian components gives exactly
2 Σₖ(gₖ²+hₖ²λₖ²) at every point. Sine and cosine squares sum to one,
and each polarisation has squared length one. Thus finite total gain
bounds speed uniformly. If it diverges, at least one component has
arbitrarily large finite-cutoff gain, realised by smooth divergence-free
trigonometric polynomials. This includes the unrestricted small leakage
case above, by taking arbitrary small-energy fluid fields.

For gₖ = (1+|k|)^(−s), s > 0, and λ = 0, dyadic shells of radius R
have order R³ modes. The squared gain is finite exactly for s > 3/2.
At equality the worst speed grows like the square root of the number
of shells. In the weighted model a power-law λ needs the same strict
threshold since h² tends to one.

[Port.lean](Port.lean) verifies the inverse, energy identity, bypass
and exact scalar finite gain plus the equal-coefficient leakage example. The Fourier argument is on paper.
This test decides a uniform speed bound across allowed configurations.
It does not show that any turbulent trajectory visits the large states,
that a small-scale filter is physically realised, or that gradients stay
bounded. A finite-time singularity question additionally needs a rule
selecting histories, a duration observable and a fluid evolution law.
The [uncoupled balances](CONCENTRATION.md) need exchange terms if the
substrate transfers energy or vorticity to the fluid.

## What a phase snapshot can supply

For unit planar phase vectors vᵢ, let G be their dot products and A
their signed areas. Reflection keeps G and reverses A. One independent
sign of a nonzero Aₐᵦ suffices to recover all signed areas since

    Aₐᵦ Aᵢⱼ = Gₐᵢ Gᵦⱼ − Gₐⱼ Gᵦᵢ.

For N phases the mean squared area over all ordered pairs is
(1 − R₂²)/2 where R₂ is the magnitude of the mean doubled-angle
vector. As R₂ approaches one this average falls, so an arbitrary
reference pair can become unreliable. [Orientation.lean](Orientation.lean)
checks these identities in unnormalised form. Opposite common rotation
rates can pass through the identical phase snapshot, including all
signed areas. Spatial orientation alone therefore supplies no chronology.
