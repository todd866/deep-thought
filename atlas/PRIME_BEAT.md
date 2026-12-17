# A nearly stationary correlation in a reversible prime flow

Use angular coordinates θ_p modulo 2π and rates ω_p = log p in radians
per time unit. This convention differs from the unit-turn coordinates
in [Phase torus](PHASE_TORUS.md) by a factor of 2π. Fix consecutive
squarefree integers n,n+1 with n ≥ 2. Include every prime dividing
either number. Assign k_p = +1 for divisors of n+1 and −1 for divisors
of n. There are d coordinates. Under θ(t) = θ(0)+ωt the phase Φ = k·θ
rotates at

    Δ = log((n+1)/n),     1/(n+1) ≤ Δ ≤ 1/n.

No nonzero integer combination of these frequencies vanishes. Exponentiate
a proposed relation and compare prime multiplicities. Nevertheless the
collective period lies between 2πn and 2π(n+1). The joint phase gives
a circle coordinate on the torus. Keep any d−1 original angles and replace
the omitted one by Φ. The integer change of variables has determinant
±1, so this is invertible on the torus. Its fibres are connected tori.
A complete turn of Φ need not return the individual angles.

## A selective measurement

Start from density 1 + a cos Φ relative to uniform probability, |a| ≤ 1.
At time t the density is 1 + a cos(Φ−Δt). Integrating out any angle kills
the cosine exactly. Every proper coordinate marginal remains uniform.
For the free flow even the whole time history of a fixed proper subset
has the same law as under a uniform initial population, since that
history is a deterministic function of just those initial angles.

The complex joint mean E exp(iΦ) = (a/2) exp(iΔt) retains its magnitude.
The density changes by at most |a| T/n in sup norm through time T.
At time π/Δ the contrast reverses exactly. A finite record with bounded
error can confuse this drift with a constant pattern. The flow has no
attractor, and this construction assumes the initial correlation.
For a dimension-independent Lipschitz budget L in turns choose
|a| ≤ min(1,L/(2π√d)). This also reduces the available signal.

## A ten-mode witness

    2·3·5·7·11·13·17 = 510510
    19·97·277 = 510511

The slowest pair difference is log(19/17). Since this is at least 2/19,
its rate exceeds the collective rate by a factor greater than 50,000.
Exact integer comparison of all (3^10−1)/2 = 29,524 nonzero coefficient
patterns in {−1,0,1} up to overall sign puts the slowest proper subset
at log(1939/1938), over 260 times faster than the full pattern. This
comparison excludes higher harmonics.

In general, any competing pattern in this alphabet gives a ratio A/B > 1
of disjoint products with AB ≤ n(n+1). Then B(B+1) ≤ n(n+1) and B ≤ n,
so A/B ≥ (n+1)/n. Equality requires both complete products, unique by
factorisation. The slowest pattern is unique up to sign.

## An unbounded family

For P ≥ 3 force n ≡ p modulo p² for every prime p ≤ P. The Chinese
remainder theorem gives a progression n = b + Mj with M the product
of those squares, b positive. None of those p² divides n or n+1.
Among 1 ≤ j ≤ X each other prime q excludes at most 2X/q²+2 indices
because M is invertible modulo q². Only q ≤ √(b+MX+1) matter. Thus the
total excluded is at most 2X/P + 2√(b+MX+1), by comparison with the
integral of 1/x². For fixed P this leaves infinitely many admissible
pairs. If r primes were forced then n ≥ r! and the collective period
exceeds 2πr! for r ≥ 2. Here r counts forced primes, not the final
dimension. No bound on the largest individual frequency is imposed.

## What would create a lock?

Add the explicit joint feedback θ′ = ω − (g/d) k sin Φ. Since k·k = d,
the exact scalar equation becomes Φ′ = Δ − g sin Φ. For g > 0 a stationary
phase exists exactly when g ≥ Δ. For g > Δ the branch arcsin(Δ/g)
has negative linearisation −√(g²−Δ²). Equality gives a degenerate
equilibrium. Orthogonal velocity components remain unchanged.

This is a deliberately chosen d-way interaction. Its availability and
cost are extra assumptions. On a locked fibre the Haar distribution
still projects to uniform measure on every proper coordinate subset
by the invertible coordinate description above. Thus a genuinely locked
ensemble and an unlocked one can share every proper instantaneous
marginal. Their subset time histories can differ under feedback.
The free flow preserves volume. With feedback the divergence is
−g cos Φ, so attraction introduces contraction near the stable fibre.
The threshold alone supplies no thermodynamic ledger or record-writing law.

A frequency error bounded by η per oscillator changes signed detuning
by at most dη, attainable by aligned signs. Robust existence of a fixed
phase for all such errors needs and suffices for g ≥ Δ+dη. The small
ideal threshold does not imply robustness. Consecutive integers and
unique factorisation provide the example. Any real frequencies with
the same signed sum give the same phase equation. Prime frequencies
are not required by this mechanism.

## Verification boundary

[Lean](PrimeBeat.lean) checks the explicit ten-prime identity, scalar
period, drift and reversal, the product-budget inequality and scalar
equilibrium criterion. [Exact tests](test_prime_beat.py) check the
finite spectrum, a thirteen-prime witness and antipodal cancellation.
The progression, invariant-fibre and stability arguments are paper
derivations. This model concerns an ensemble of phases in one system
with a fixed union of frequencies. All claims about proper marginals
refer to integrating the joint law, not to time averages of one orbit.
