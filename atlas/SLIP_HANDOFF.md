# A switch forces two simultaneous peaks

The [weighted network result](SLIP_SPREAD.md) identified how a single
static source can spread small responses efficiently. A complete path
has an additional constraint that no amount of connectivity removes.

Take 2n sites with n ≥ 1, 0 ≤ a < 3b, B = n(5a/9+b) and λ = b−a/3.
Let a continuous path deform one staggered plan into the opposite plan.
Assume drag stays strictly below B + λ/2, which includes baseline drag.
There is no additional bound on the circular endpoint errors.

**At some point an even and an odd site both attain the same strictly
positive global maximum p of absolute circular deviation.** The sites
need not be adjacent. The statement allows more than two maxima.

Consequently no single-source positively pinned equilibrium can match
that snapshot exactly. This holds even if the source, symmetric normalised
coupling matrix and positive pinning μ are selected after seeing it.

## How the handoff is forced

Write A and B′ for the maximum deviations on the even and odd sublattices.
They are continuous because distance to the nearest integer is Lipschitz.
Track one adjacent pair using u = even winding − 1/2 and
v = 1/2 − odd winding. Both start positive and end negative. The proof
uses a continuous scalar

    max(min(u,v), min(B′−A,u), min(A−B′,v)).

It must vanish somewhere. When A < B′ a zero forces u=0, giving an
even half-turn and contradicting A < B′. The opposite case forces an
odd half-turn and the same contradiction. Thus A=B′.

Could both be zero? Then every winding is an integer. By the
[integer cost identity](SLIP_SWITCH.md) each nonnegative link term L
is strictly below one. On the chosen pair this requires the windings
to sum to one. Hence u=v and the scalar can only vanish at u=v=0,
impossible for integer windings. This excludes resetting the signal
between peaks. The drag allowance λ/2 is sufficient for this argument.
Its sharpness has not been established. With enough extra drag the
unmodified integer sweep can return to zero deviation between flips.

## A quantitative failure of the single-source model

Let δ be the largest absolute sitewise error in fitting this snapshot.
At least one peak is away from the source. Its fitted value is at least
p−δ, but its weighted neighbour average is at most p+δ. Equilibrium
therefore requires (1+μ)(p−δ) ≤ p+δ, or

    δ/p ≥ μ/(2+μ).

For μ=1, at least one site misses by a third of p. This concerns error
relative to the snapshot peak, not a universal positive absolute error.
As μ approaches zero the bound weakens.

The factor is attainable at a snapshot. The [shortcut](SLIP_GATE.md)
on four sites with a=b=1 has a point with two peaks of 1/4 turn and
two zeros. Couple the two peaks as one unit-weight pair and the zeros
as another. Set the fitted peaks to p+δ and p−δ with δ at the bound
and put the source at the larger one. The second pair stays at zero.
This example allows a disconnected matrix and fits only that snapshot.

The result constrains a proposed instantaneous readout of deviations.
Multiple sources, nonlinear responses or dynamical memory remain possible.
No physical evolution or unique alternative mechanism follows.

Run atlas/check-slip-handoff.sh and python3 -B -m unittest atlas/test_slip_handoff.py.
The Lean statements handoff, impossible and relative_error cover all
paths under the assumptions. The examples use exact fractions.
