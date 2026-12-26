# Predictive memory survives imperfect reproduction

For a finite joint law P of past X and future Y, choose any test event E
on pairs. Write π = (P_X × P_Y)(E), its probability under independent
sampling. Suppose a candidate joint law Q has total variation distance
at most ε from P and makes the blocks independent conditional on one
of r hidden states. Then

    r π ≥ max(0, P(E)−ε)³.

No matching of the candidate's marginals is assumed. The test may accept
a strict subset of the true pairs. Error here concerns the distribution
of the **entire pair**, not the fraction of wrong bits or one-step errors.

## Consequence for the prime tower

Use the legal joins in [Tower Memory](TOWER_MEMORY.md), so P(E)=1.
The same upper bound on π gives the following lower bounds on r.

| Frames per side | Exact | TV ≤ 10% | TV ≤ 50% | TV ≤ 90% |
| ---: | ---: | ---: | ---: | ---: |
| 256 | 3,490,136 | 2,544,309 | 436,267 | 3,491 |
| 1,024 | 34,356,734,054 | 25,046,059,125 | 4,294,591,757 | 34,356,735 |
| 4,096 | 205,177,519,376,562 | 149,574,411,625,514 | 25,647,189,922,071 | 205,177,519,377 |

For every fixed ε < 1 the required state count still grows faster than
any polynomial. Equivalently every polynomial-size family of these
generators has joint total variation tending to one. This applies to the
stationary law with constant payload, whose entropy rate is zero.

## Proof by retaining the common mass

Write Q = Σ wᵢ μᵢ × νᵢ. Keep the fraction f(x,y) = min(P(x,y),Q(x,y))/Q(x,y)
on E and zero elsewhere, including where Q vanishes. The retained measure
R = fQ is dominated by P and has mass A ≥ P(E)−ε since the full overlap
has mass 1−TV. For component i suppress subscripts and set

    u(x) = Σ_y ν(y) f(x,y),   v(y) = Σ_x μ(x) f(x,y),
    a = Σ_x μ(x) u(x) = Σ_y ν(y) v(y).

The retained component marginals are μu and νv before weighting.
Their product on E has mass at least the expectation of fuv under μ×ν.
This expectation is at least a³. Indeed on pairs with f positive both
degrees are positive almost surely. Apply arithmetic-geometric mean to
uv, a³/u and a³/v. Multiply by f and average. The right side is 3a³,
while each reciprocal term costs at most a³ because averaging f over
the opposite coordinate gives exactly the corresponding degree. Take
the terms as zero on discarded pairs.

Since R_X ≤ P_X and R_Y ≤ P_Y, keep just matching component indices in
their product. Cauchy–Schwarz and convexity of x^(3/2) give

    rπ ≥ r Σ wᵢ² aᵢ³ ≥ (Σ wᵢ aᵢ^(3/2))² ≥ (Σ wᵢ aᵢ)³ = A³.

## How much can the general inequality improve?

Take r disjoint groups of t symbols. Q selects a group uniformly and draws
each coordinate independently uniformly inside it. Put P on the diagonal
with mass 1/(rt²) at each grouped symbol, spreading the remaining mass
over M further diagonal symbols equally. For E the diagonal the overlap
is A = 1/t and

    rπ = A³ + r(1−A)²/M.

Letting M grow shows sharpness at these overlaps. This does not establish
optimality of the tower-specific phase gap estimate.

## Formal verification

[Full Lean proof](TowerJoint.lean) · [Run the audit](check-tower-joint.sh)
· [Supporting inequalities](TowerTolerance.lean)

The theorem `DeepThought.TowerJoint.robust` proves the finite-law result
above for **any score E(x,y) between zero and one**. In that version P(E)
means the mean score under P and π means its mean under independent draws
from the two P marginals. For an event take its indicator. The model is an
explicit finite mixture of normalised product distributions. Its weights
are nonnegative and sum to one. Zero-weight states and zero marginals are
allowed. The proof works with unnormalised retained rows and columns, so
it does not condition on a zero-probability event.

The formal error is the sum of the positive parts of P−Q. The theorem
`totalVariation` identifies it with half the sum of absolute differences
for normalised laws. The main theorem needs only nonnegativity of P under
the positive-part formulation. The checker concatenates the supporting
inequalities before checking the proof and audits the seven public results.

[Tests](test_tower_tolerance.py) check all binary pair events for quarter-grid
targets and product parameters, diagonal examples and rational state bounds.
[Calculator](tower_tolerance.py). The tower-specific estimate of π and the
sharpness construction remain paper arguments.

[Shared phase cost](PHASE_COST.md) improves the bound to a square for a common uniform label and solves that finite optimisation exactly.
