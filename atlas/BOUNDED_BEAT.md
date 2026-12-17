# Reversible phase alignment with energy bounded below

Use the [reversible beat](REVERSIBLE_BEAT.md) on a d-torus in radians.
Write Φ = k·θ, k_i = ±1, Δ = k·ω > 0, g ≥ 0 and

    v(θ) = ω − (g/d) k sin Φ,    F(Φ) = Δ − g sin Φ.

Choose V > 0 bounding ‖v‖, for example ‖ω‖ + g/√d. Work in dimensionless
canonical coordinates. The linear Hamiltonian p·v is unbounded below.
Two modifications show which features of the phase evolution survive.

## An invariant graph with a strictly convex kinetic term

    H₁ = p·v + ‖p‖²/2 + V²/2 ≥ (‖p‖−V)²/2.

The equations are θ′ = v+p and p′ = −Dvᵀp. The graph p = 0 is
invariant, so the prescribed phase motion occurs for all time, even
above the locking threshold. This uses a singular momentum preparation.
A perturbation changes the phase velocity immediately. H₁ is also
‖p+v‖²/2 + (V²−‖v‖²)/2, with a position-dependent momentum shift.

## An open set of independent launches

Given M > 0 write r = ‖p‖ and set

    H₂ = p·v + V max(r−M,0)³ + V(M+1).

This C² Hamiltonian is nonnegative. For r ≤ M+1 use p·v ≥ −Vr.
For r ≥ M+1 use (r−M)³ ≥ r−M. It grows uniformly to infinity with r.
Both Hamiltonians therefore have compact energy sublevels and complete
flows. Both reverse under (θ,p) ↦ (πk/d−θ,p), an anti-symplectic
involution preserving the Hamiltonian. Neither is a conventional
unshifted kinetic-plus-potential model.

Inside r ≤ M the added radial force in the angle equation vanishes,
including at the boundary. Thus θ′ = v and p′ = g P k cos Φ where
P = k·p/d. The momentum component perpendicular to k stays fixed and
P(t) = q(t)P(0), q′ = g cos Φ q, q(0) = 1.

For 0 ≤ g < Δ, differentiation gives q(t) F(Φ(t)) = F(Φ₀). Hence

    0 < q ≤ Q = (Δ+g)/(Δ−g).

The upper endpoint occurs for a trajectory from −π/2 to π/2, since
F is strictly positive. If all initial momenta satisfy ‖p₀‖ ≤ r₀
and M ≥ r₀ Q, the explicit linear-lift trajectory stays in the ball
for every positive or negative time by orthogonal decomposition.
It therefore solves the modified equations globally by uniqueness.

In particular take independent uniform initial angles and any independent
smooth momentum density supported in the initial ball. The whole angular
ensemble law from Reversible beat is exact, including the return to
independence after each collective period. Every momentum also returns
because F returns. The full state may translate in the transverse angles.
The price of this construction is a flat radial term over the operating
range. The Hamiltonian is affine in p there. No positive-definite momentum
Hessian can give the same instantaneous angle velocity on an open momentum
ball, since that would require ∂H/∂p constant across that ball.

## A sharp dynamic range constraint

For any g, let R(t) be the magnitude of the first collective Fourier
coefficient starting from independent uniform phases. In the matrix
solution of Reversible beat, q = |b z₀ + conjugate(A)|² and
R = |b|/|A| with |A|²−b² = 1. Varying the unit phase z₀ gives

    max q(t) = (|A|+|b|)² = (1+R(t))/(1−R(t)).

Suppose a canonical map on the same cotangent bundle reproduces this
exact angular map independently of initial momentum on the full ball
of radius r₀ > 0 at every starting angle. For its angular derivative D,
the momentum derivative is D^(−T) by symplecticity. Along the unit
direction k/√d this derivative multiplies by q, independently of p₀.
The images of the two opposite radius endpoints above a maximising
initial angle are therefore separated by 2r₀ max q. A common output
momentum bound M forces

    M/r₀ ≥ (1+R)/(1−R),    R ≤ (M−r₀)/(M+r₀).

The second construction attains this bound on any finite observation
interval by choosing M from the peak R on that interval. For g < Δ
the all-time peak is g/Δ. A peak of 0.999 requires a radius ratio of
1999, distinct from the mean multiplier of about 999.5. At or above
threshold R tends to one, so no compact energy sublevel can reproduce
this precise momentum-independent motion forever on a full initial ball.
The zero graph escapes this obstruction because r₀ = 0.

The radius comparison fixes canonical coordinates and the target phase
map. It is neither an energy dissipation law nor a constraint on arbitrary
models producing the same single observed statistic. The d-way interaction
is supplied, and the model already uses a time parameter.

## Strict convexity at finite precision

For ε > 0 use Hε = p·v + ε‖p‖²/2 + V²/(2ε). This is nonnegative
by completing the square and strictly convex in p. The momentum is
not frozen in either construction. Its equation is −Dvᵀp, coming from
the angle derivative of p·v. Since ‖Dv‖ ≤ g, starting in the ball of
radius r₀ gives ‖p(t)‖ ≤ r₀ exp(gt) for t ≥ 0. For the same initial angles
let D(t) be the norm of the difference of real angle lifts relative to
the prescribed flow. The velocity difference is bounded by
g D(t) + ε r₀ exp(gt). Integrating gives

    D(t) ≤ ε r₀ t exp(gt),
    |Rε(t)−R(t)| ≤ √d ε r₀ t exp(gt).

The second estimate follows by coupling the two ensembles at launch and
using the Lipschitz bound for the complex exponential. Thus any finite
accuracy and horizon admit a strictly convex realisation with a full ball
of initial momenta. The estimate deteriorates with time and the curvature
can become extremely small. No uniform long-time approximation follows.
With independent uniform initial angles and independent momenta, every
proper instantaneous angle marginal is still exactly uniform. Conditional
on initial Φ and p, the collective phase and momentum evolve autonomously,
so the remaining initially uniform angles undergo a common translation
for that conditional ensemble.

## Verification

[Lean](BoundedBeat.lean) checks the scalar conservation derivative,
speed bounds, ratio extremum, orthogonal norm estimate and both energy
lower bounds and the radius-ceiling equivalence. [Tests](test_bounded_beat.py) check the exact solution
numerically across the threshold. The symplectic necessity, continuity
and ensemble arguments are paper proofs.
