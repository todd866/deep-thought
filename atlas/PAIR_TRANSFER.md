# Creating and reading a hidden joint correlation with pairwise flows

Start with independent uniform phases (x,y,z₁,…,z_{d−2}) modulo 2π,
d ≥ 3. Only x moves. Each pulse uses x and one other coordinate.
The final law will have every proper coordinate marginal uniform,
yet reversing d−2 shears will recover a nonzero pair correlation.

## What must be visible during formation?

Write ρ for density relative to normalised uniform volume and
H = ∫ ρ log ρ. Assume a smooth deterministic flow with compression
−div v = Σ_S c_S(t,θ_S), each S a proper coordinate subset of size
at most r. Pairwise vector fields satisfy this with r = 2. The sum of
the uniform means of c_S is zero by periodicity. Differentiation along
trajectories and marginalisation give the exact identity

    H′(t) = Σ_S ∫ c_S (ρ_S−1).

If each active marginal stays within total variation e of uniform, then

    H(T) ≤ e ∫₀ᵀ Σ_S (sup c_S − inf c_S) dt.

Subtract the midpoint of each range and use ∫|ρ_S−1| ≤ 2e.
When all these marginals are exactly uniform throughout, H stays zero.
Strict convexity then forces the full law to stay uniform. In particular
a nonuniform final law forces a transient deviation in at least one
active marginal. This is a statement about simultaneous distributions,
not a guarantee that the observer has a detector for the deviation.
At a final state with uniform individual phases H equals total correlation.

## Write a pair correlation

Choose integer n ≥ 1 and 0 < a < 1. Raise A smoothly from zero to a.
Use the velocity

    x′ = −A′ sin(n(x+y)) / (n(1+A cos(n(x+y)))).

The positive denominator makes the lift x + A sin(n(x+y))/n strictly
increasing in x. It is conserved by the motion. Thus the new density
is exactly 1+A cos(n(x+y)), with pair moment E exp(in(x+y)) = A/2.
The pair total variation from uniform is A/π. The compression is
A′(cos(n(x+y))+A)/(1+A cos(n(x+y)))² by differentiating the velocity.

## Transfer it to the full set

For each remaining z apply the shear x ↦ x + h(z)/n with

    h(z) = 2 arctan(√3 sin z).

Each map is the endpoint of a smooth volume-preserving pulse multiplying
the displacement by a control increasing from zero to one. The lift is
periodic in z and requires no discontinuous phase cut. Its crucial
property is E exp(ih(z)) = 0 under uniform z. The sine cancels by
translation by π. The cosine is the derivative of the periodic function
arctan(sin z cos z/(1+sin² z)), proving zero mean.

The final density is 1+a cos Ψ, where

    Ψ = n(x+y) − Σ_j h(z_j).

Omitting x or y kills the contrast by periodic integration. Omitting
any z_j kills it by the preceding zero mean. This proves equality of
every proper coordinate marginal with uniform. The full moment
E exp(iΨ) = a/2 survives. The construction increases the order of the
dependence while preserving H throughout the shear stage. With
s = √(1−a²) the final total correlation is

    H = 1−s + log((1+s)/2).

Indeed 1+a cos u = ((1+s)/2)|1+(a/(1+s))exp(iu)|². Expand the log
in a convergent series. Only its constant and first cosine terms
contribute to the weighted integral. For a = 0.8 the result is about
0.177 nats, the transient pair moment is 0.4 and the final pair moment
is zero.

## Read it back

Subtract the same shears from x. As long as at least one remains the
pair moment is zero. After the last inverse shift the original pair
moment returns exactly. Reversing the write pulse as well restores the
initial state. With the velocity switched off the final pattern stays
fixed. No claim of robustness under continued disturbances follows.

At all intermediate times the nonconstant density terms have x and y
frequencies ±n, including during partial shears. Choosing n > K makes
every nonconstant Fourier reading in the box |k_i| ≤ K exactly zero
throughout, even though the full pair marginal deviates during writing.
The first spatial derivative of the writing velocity is bounded
independently of n for fixed control. The second derivative generally
grows with n, consistent with [Curvature band](CURVATURE_BAND.md).

The schedule, star interaction graph and phase function are supplied.
This gives reversible maps under reversed control, not autonomous
self-organisation. The write pulse compresses phase volume. An extended
Hamiltonian realisation would have to track compensating variables.

[Lean](PairTransfer.lean) addresses the density floor, shear primitive,
half-turn symmetry and integrated rate implication. The continuity
equation, marginal identity and entropy calculation are paper arguments.
[Tests](test_pair_transfer.py) check omission, inverse pulses, pair
readback and entropy numerically.

## Interaction count and readback tolerances

The protocol uses d−1 pair pulses. For a deterministic protocol without
shared random inputs or hidden auxiliary variables, draw an edge for
each distinct interacting pair. If the graph is disconnected, each
component evolves from its own independent initial variables. The
resulting law factors across components. Every component is a proper
subset, so uniform proper marginals force the product to be uniform.
A connected graph needs at least d−1 edges. This proves minimality for
the number of distinct pair links and for sequential single-link pulses,
without bounding parallel time. The controls can be smooth with flat
endpoints. No jump or discontinuous update is needed.

Suppose the inverse shear for z_j leaves a residual displacement
e_j(z_j)/n in x. The recovered complex pair moment is exactly

    (a/2) ∏_j E exp(i e_j(z_j)).

This follows by changing variables back to the written pair and the
independent controls. For uniform bounds |e_j| ≤ η_j ≤ π/2 its magnitude
is at least (a/2) ∏ cos η_j by taking the real part of each factor.
If each residual is equally likely ±η independently, the bound is
attained. In the smooth example e_j(z) = η sin z the factor is
1−η²/4+O(η⁴) by Taylor expansion. Hence a fixed fractional readback
can be guaranteed for equal errors of order 1/√d in phase units.
In displacement units the tolerance also shrinks as 1/n.
A deterministic common offset merely rotates the complex moment.

## What a single configuration tells us

Let an equally likely sign S select the written amplitude +a or −a.
The two final conditional densities are 1±a cos Ψ. Every proper
coordinate marginal has the same law under both signs and hence zero
mutual information with S. The full mixture is uniform. The information
between S and the full sample is therefore exactly H nats, since the
two conditional divergences from uniform coincide. The optimal one-shot
decision takes the sign of cos Ψ. Its success probability is 1/2+a/π,
by integrating the larger conditional density with prior weight 1/2.
Reversing the shears makes this same decision possible using x and y
alone. The reversal itself needs access to all the z coordinates.

For a = 0.8 one sample succeeds about 75.46% of the time. Exact recovery
of the ensemble moment is different from error-free recovery of a bit.
Over N independent preparations with the same sign, the sample mean of
cos Ψ has conditional mean ±a/2 and variance (1/2−a²/4)/N. Chebyshev
bounds the classification error by (2/a²−1)/N. This assumes independent
preparations, not repeated readings of a frozen configuration.
