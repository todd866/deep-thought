# Order from equilibrium, and a limit on what that equilibrium can explain

Can the [dependency order](SLIP_HISTORY.md) be obtained from a symmetric
interaction law? In this test, each site of a finite ring is coupled to
its two neighbours with equal springs. Each has the same positive
restoring coefficient μ in units of the coupling. Allow one externally
forced site. Away from it the nonnegative response h satisfies

    (2+μ) hᵢ = hᵢ₋₁ + hᵢ₊₁.

The proposed readout is direct. h is the absolute circular deviation at
each site of a candidate motion. The spring law is an added hypothesis,
separate from the quadratic drag used to evaluate that motion.

## A spatial order without a directed graph as input

Every positive response away from the source has a strictly larger
neighbour, since the sum of its neighbours exceeds twice its own value.
Following larger neighbours terminates at the source on a finite ring.
Orient edges from higher to lower values. This gives an acyclic graph,
possibly with ties between incomparable sites. A positive maximum singles
out the source. The zero-pinning constant solution shows why strict
pinning matters.

Lean constructs a comparison with the zero solution and reuses the
history theorem to bound the length of a descending chain at a required
switch snapshot. This is an order by amplitude. The statics do not
determine which site changed first, a physical time direction, or the
speed of propagation.

## A mechanism excluded by the same proof

For 2n sites with n ≥ 2 and 0 < 3a < b, keep drag at baseline and peak
summed squared circular error below or equal to 1/4 + ε turns². Write
c = (b−3a)/(48b). Every continuous switch has a half-turn snapshot where
the remaining sites have total absolute deviation H ≥ c and squared
deviation at most ε by [SlipHelpers](SLIP_HELPERS.md).

If the spring model fits, the half-turn site must be the source. Write
l and r for the neighbouring responses. Summing the equations gives

    μ H = 1 − l − r.

Hence μ ≤ 1/c. Each neighbour sees at least the source's half turn in
its input, so each is at least c/[2(1+2c)]. Therefore

    ε ≥ c²/[2(1+2c)²].

This positive lower bound is independent of ring size and pinning. It
is conservative. For smaller positive ε the distributed construction
is feasible on all sufficiently large even rings, yet every admissible
path contains a snapshot that fails the spring equations for every
source and every μ > 0. Retuning μ or moving the source between snapshots
cannot evade that conclusion.

For a=1, b=4 the excluded range is 0 < ε < 1/75,272. At ε=1/150,544,
four million sites suffice by the earlier construction. This uses the
analytic bound 484/(41n+66), not a simulation or a minimum size claim.

The exclusion is specific to a single source, equal nearest-neighbour
couplings, uniform positive pinning and direct readout. Time-dependent
responses, variable coupling and collective readouts remain open.

## Checks

Run atlas/check-slip-static.sh for the Lean audit. The main statements
are source_path, long_descent, obstruction and separation. Run
python3 -B -m unittest atlas/test_slip_static.py for independent rational
checks on 36 profiles with hⱼ = (qʲ + q^(2n−j))/(2(1+q^(2n))) and
μ = (1−q)²/q, the example size bound and the zero-pinning exception.
