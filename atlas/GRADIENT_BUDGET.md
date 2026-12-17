# How much correlation can a finite compression budget hide?

Start with independent uniform phases on a finite torus with normalised
volume μ. Let a smooth velocity field have |div v| ≤ L and write A = LT.
For the joint density ρ at T the following bounds are sharp as suprema:

    ∫ ρ log ρ dμ ≤ A − 1 + exp(−A)
    ∫ ρ^(1+a) dμ ≤ ((1+a) exp(aA) + a exp(−(1+a)A))/(1+2a),   a > 0.

The first bounds total correlation in nats. Indeed the left side equals
total correlation plus the sum of marginal divergences from uniform.
Equality of those two information measures holds for uniform marginals.
For a one-phase cotangent lift the second bounds the initial ensemble
mean of q^a where q is the inverse angular Jacobian. In particular the
mean multiplier is at most (2 exp A + exp(−2A))/3. In higher-dimensional
flows divergence controls volume, and individual shear sensitivities
need not obey a bound on this scale.

These bounds remain sharp when every proper coordinate marginal has
to stay uniform and the first K harmonics of the joint phase must
vanish throughout the observation window, for any fixed finite K and
d ≥ 2. No minimum angular speed is required.

## Why subtracting the density floor matters

For L > 0 rescale time to L times elapsed time, so |div v| ≤ 1. The
case L = 0 preserves uniform volume. Put c = −div v. Its uniform mean
is zero by periodicity. The characteristic equation gives ρ ≥ exp(−t).
Differentiating along trajectories gives

    H′ = ∫ c ρ dμ = ∫ c (ρ−exp(−t)) dμ ≤ 1−exp(−t),
    M′ = a ∫ c ρ^(1+a) dμ ≤ a (M−exp(−(1+a)t)),

where H and M are the two left sides above. For the second line use
the corresponding powered floor. Integrate from H(0)=0, M(0)=1 with
integrating factor exp(−at) for M. This yields the displayed formulas.

## A flow attaining the bounds

On one circle in turns let x be signed displacement from zero in
[−1/2,1/2]. Set

    x′ = −sign(x) min(|x|,1/2−|x|).

This continuous Lipschitz field has derivative −1 in the inner half
and +1 in the outer half. Backwards trajectories from the outer half
stay there. Thus ρ = exp(−t) everywhere in that expanding region.
The inequalities above are equalities since c = 1 wherever the density
exceeds its floor. More explicitly the absolute radius u = 2|x| starts
uniform on [0,1]. At time A it is

    u exp(−A)                         if u ≤ 1/2,
    exp(−A)/(4(1−u))                  if 1/2 < u < 1−exp(−A)/2,
    1−(1−u) exp(A)                    otherwise.

These expressions follow by solving u′ = −min(u,1−u) on either side
of 1/2. They give the inverse derivative q used in the numerical checks.
The cornered field is Lipschitz. Smooth periodic convolution preserves
the slope bound and converges uniformly to the field. Trajectories
converge uniformly on finite windows by the Lipschitz estimate.
Except at the two kinks the derivatives of the smoothed field converge
locally uniformly. Every trajectory visits those kinks at most at isolated
times. Dominated convergence in the log Jacobian and then in the initial
ensemble gives the same suprema for smooth fields.

## Why no other flow concentrates more mass

Take any final measurable set of volume s and follow it backwards.
Its current volume w has growth rate at most min(w,1−w) because both
the set and its complement have divergence magnitude at most one and
their volume changes cancel. One can differentiate the transported
volume by integrating the backward Jacobian over the fixed final set.
Comparison with the scalar equality gives

    ∫_set ρ dμ ≤ G_A(s) =
        s exp(A)                      if s ≤ exp(−A)/2,
        1−exp(−A)/(4s)                 if exp(−A)/2 < s < 1/2,
        1−(1−s) exp(−A)                otherwise.

The centred interval of length s in the circle example attains this
for every s by inversion of the radius formula. For any real b,
∫ max(ρ−b,0) dμ is the supremum over sets of their mass minus b times
their volume. Thus the example maximises every such integral. Piecewise
linear convex functions are affine terms plus nonnegative sums of these
hinges. Uniform polygonal approximation on [exp(−A),exp(A)] extends the
comparison to every continuous convex function of the density.

## Direct check in final coordinates

Set b = exp(−A). Differentiating the mass curve gives final density
1/b on [0,b/2], b/(4s²) on [b/2,1/2], and b on [1/2,1] in the uniform
radius coordinate. The middle region contains the trajectories that
crossed from expansion into compression. Its contribution cannot be
dropped. For example the second moment is

    1/(2b) + (1/b−b²)/6 + b²/2 = (2/b+b²)/3.

For entropy the three contributions are A/2, A/2−1+b+Ab/2 and −Ab/2,
respectively. These give zero entropy and second moment one at launch.
At A = 1 the bounds are 0.367879 nats and 1.857300, respectively.

## Hide the extremum beyond a measurement band

Take phases in turns, Φ = k·θ mod 1, with all k_i = ±1. If w is the
circle velocity above, prescribe

    θ′ = L k w(nΦ)/(dn),      n > K.

Then nΦ evolves by the circle law at rate L, and the divergence is
L w′(nΦ). The velocity Jacobian has operator norm at most L wherever
defined. The collective phase speed is at most L/(4n). Every proper
coordinate marginal stays uniform by conditional translation given
the initial Φ. The initial uniform law and the flow are invariant under
phase translations by 1/n in the sense that the flow commutes with them.
All joint harmonics 1 through K therefore vanish for the entire history.
The density is the replicated circle density, with identical entropy
and moments by integration over n periods. Smoothing w before replication
keeps these symmetries. A proper marginal cannot distinguish this evolution
from the stationary uniform population via instantaneous distributions.
The same statement need not hold for paired trajectories.

There is no assumption that the dynamics discover this joint interaction
on their own. The bounds quantify what a prescribed compression budget
can hide. A frequency cutoff or a uniform bound on higher spatial derivatives
would restrict this construction.

[Lean](GradientBudget.lean) verifies the floor subtraction and integrates
both scalar differential inequalities, assuming the rates. The flow
identities, sharpness and set comparison are analytic arguments.
[Tests](test_gradient_budget.py) check the forward and inverse maps,
initial and final quadrature, replicated cancellation and a smooth
comparison flow. The comparison test samples a particular alternative
and is not a proof of optimality.
