# What remains hidden after every proper coordinate marginal is known?

Fix d ≥ 2. On the unit d-cube with Euclidean W₂ error δ, the worst-case
number of retained bits has order δ^(−d) as δ tends to zero. **Giving
the decoder every proper coordinate marginal for free preserves this
order.** The lower bound persists even among smooth probability densities
between 1/2 and 3/2 with all proper marginals uniform. Constants depend
on d. The smooth family has no shared derivative bound.

This extends the [one-dimensional record](QUANTILE_RECORD.md). Here the
unknown is a law of joint configurations. The coordinates must be paired
within each sample. Data from arbitrary rotated projections or dynamical
experiments are outside this claim.

## An exact finite example

Split each axis into m equal intervals. In each of the N = m^d cells
place mass 1/N equally on one parity class of its quarter and three-quarter
vertices. The parity choice is one independent bit per cell. Flipping
one unobserved coordinate pairs the classes without changing anything
observed. Thus every proper coordinate marginal is identical across all
2^N laws, including when all these marginals are available together.
The complete coordinate product of the local ±1 labels reads the cell bit.

For two masks at Hamming distance H, the exact transport cost is

    W₂² = H / (4 m² N).

Mass in every differing cell must move at least 1/(2m), the smallest
spacing of distinct vertices anywhere. Flipping one fixed coordinate in
each differing cell attains this bound. A decoder with error ≤ 1/(8m)
can merge only masks within Hamming distance N/4 by the triangle
inequality. The [ball count](QUANTILE_RECORD.md) needs at least 0.1887N
bits in the worst case. For instance in three dimensions with m = 2,
256 distinct laws on 32 points each give precisely the same three
two-coordinate marginals.

## Smooth positive densities

Take a nonzero smooth function g supported strictly inside (0,1), with
zero integral and absolute value at most one. A rescaled derivative of
a smooth compactly supported bump suffices. Put ψ(u) = ∏_i g(u_i),
A = ∫ ψ² > 0 and L = sup ‖∇ψ‖ > 0. For cell index j and sign σ_j
define on that cell

    f_σ(x) = 1 + σ_j ψ(mx−j)/2.

The perturbation vanishes near the cell boundary. Integrating out any
coordinate removes the entire perturbation. Each density is smooth,
normalised and bounded between 1/2 and 3/2. To compare σ with τ, choose
a test function equal to σ_j ψ(mx−j)/(mL) on differing cells and zero
elsewhere. It is globally 1-Lipschitz by the gradient bound. Its mean
difference is A H/(m L N). Every coupling has RMS displacement at least
that large, by the Lipschitz inequality and Cauchy–Schwarz. Hence error
≤ A/(8mL) again forces fibre diameter at most N/4 bits in Hamming distance.
Choosing m proportional to 1/δ proves the lower bound.

The density can be arbitrarily smooth at each fixed scale while the
gradient grows with m. A uniform smoothness budget would be a stronger
hypothesis. This construction alone says nothing about its rate.

## A matching upper bound

Recursively partition into b = 2^d dyadic children to depth D. With r
levels remaining, quantise conditional child masses to denominator
b·8^r by flooring counts and handing leftover units to largest fractional
parts. Each coordinate changes by at most 1/(b·8^r), so total variation
is at most 8^(−r). Zero-mass children never receive a positive count.
Emit the first b−1 counts in d+3r+1 bits each and infer the last. Visit
only children with positive recorded counts. Decode each leaf at its centre.

Couple children by matching their common mass. Charge unmatched mass
the squared parent diameter, and recurse on matched mass with the two
conditional laws. In units of squared parent diameter the cost is at most

    R₀ = 1/4,   R_r = 8^(−r) + R_(r−1)/4
                     = (5/4)·4^(−r) − 8^(−r).

Thus W₂ ≤ √(5d/4)·2^(−D). Full-tree storage is at most
(b−1)(d+4) S_D bits, where S₀ = 0 and S_r = b S_(r−1) + r
sums remaining depths over internal nodes. Since S_D ≤ 2 b^D, taking
the least depth meeting the error target proves the upper order for
arbitrary laws given access to their cell masses. This is a storage
bound, with no assumption that marginal data suffice to acquire the code.

## Evidence and scope

[Lean](HiddenJoint.lean) proves parity cancellation for every statistic
invariant under one bit flip, the full sign identity, and the budget
recurrences. Transport, smoothness and counting are paper arguments.
The [rational codec](joint_record.py) takes finite weighted laws and
returns a binary string and a coupling cost upper bound. [Tests](test_joint_record.py)
enumerate all 256 three-dimensional masks at m = 2, check proper
marginals by omitting each coordinate, and exercise coding through d = 4.
