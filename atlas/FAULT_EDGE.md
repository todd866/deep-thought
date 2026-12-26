# The cost of hiding memory capacity at the threshold

Keep the [shared fault task](SHARED_FAULT.md) and the 49% individual
error rate. Let N(d) be the smallest successful panel among pairs of
populations matching all fault patterns through order d ≥ 1, where the
other population fails at every finite size. Then

    2d + 1 ≤ N(d) ≤ 6400(d + 1).

This is linear. Requiring the failing population to have at least 80%
completely random panels instead gives [fourth-power growth](FAULT_ORDER.md).
The linear example puts exactly two thirds of failing panels in that
regime. Its partner has only an exponentially small advantage even with
unlimited cells. Exact feasibility and robust feasibility are different
questions.

## Why twice the measurement order still fails

Use the hidden bias Z and fresh independent regime draws of the linked
model. Write Dₙ(z) for one minus twice the error of majority on n
independent copies at bias z, with fair ties. For opposite codewords
the likelihood ordering is majority for every z ≥ 0, hence also for
the mixture. For any two words condition on z first. Equal coordinates
give no conditional advantage and fewer differing coordinates cannot
help, since the extra samples can be ignored. Convexity of total
variation then bounds every pair by E Dₙ(Z), attained by opposite words.
The balanced history task requires this to reach 1/3.

As n increases the contrast tends to Pr(Z > 0) by the law of large
numbers and bounded convergence. Thus any failing A has Pr(Z = 0) ≥ 2/3.
In fact E_A (1−Z)^d > 2/3. Equality would require all remaining mass
at 1, contradicting E Z = 1/50 when the zero atom equals 2/3.

Take 2d−1 fair votes and independently convert each wrong vote to a
correct one with probability z. On the half of initial outcomes with
a wrong majority, mark the first d wrong votes. They all survive with
probability (1−z)^d. Thus D ≤ 1−(1−z)^d. A fair tie makes the 2d-vote
error identical by discarding a uniformly random vote. Smaller panels
cannot improve the contrast. The degree-d polynomial has equal mean
under both laws, so B also falls strictly short through 2d cells.

## Moving a tiny amount of probability off zero

Put m = d+1, y₀ = 0 and yⱼ = (m+j)/(20m) for j = 1,…,m. Let

    w₀ = 1,
    wⱼ = (−1)^j binom(2m,m) binom(m,j) j/(m+j).

These are the reciprocals of the products of all differences from each
node, normalised by the reciprocal at zero. Indeed the absolute ratio
is the product of (m+i)/|i−j| over positive i other than j. Comparing
the leading coefficients in Lagrange interpolation shows that the
weighted sum vanishes for every polynomial through degree d and is
nonzero for degree m monomials. The sum of absolute weights away from
zero is bounded by 4^m times 2^m.

Start A with mass 2/3 at zero. Start B with 2/3−a there, where
a = 1/(100·8^m). Place a|wⱼ| at each positive node in A for even j
and in B for odd j. The signed difference is exactly a times the
interpolation weights. Both have identical mass and first moment.
If A has positive-node mass s and first moment u, then s ≤ 1/100
and 0 ≤ u ≤ s/10. Add the same atom to each, with mass 1/3−s and
bias (1/50−u)/(1/3−s) in [1/20,1/10]. This fixes the marginal and
preserves the first difference at order d+1.

A falls strictly short at every finite size because even its positive
biases allow mistakes. For B, at every positive node the majority
error is at most (1−z²)^(n/2). Indeed on a wrong majority the true
word likelihood is bounded by the geometric mean of the two opposite
word likelihoods. Summing that mean over all outcomes factors into n
copies of √(1−z²).

Take n = 6400m. The error at positive nodes is at most
(399/400)^(3200m) ≤ 256^(−m) by (1+1/399)^400 ≥ 2.
Twice this bound is less than a since 32^m > 200 for m ≥ 2.
Hence B has contrast at least (1/3+a)(1−2·256^(−m)) > 1/3.
The existing calibrated decoder gives exact uniform sampling.

## Verification boundary

[Lean](FaultEdge.lean) checks finite weighted exclusion given the
pointwise bound, anchor range, tail comparison and threshold crossing.
The probability arguments and interpolation identity above are paper
proofs. [Audit](check-fault-edge.sh). [Exact rational construction](fault_edge.py)
and [tests](test_fault_edge.py) check selected orders through 100,
small majority cases and the sufficient tail certificate. The bound
concerns one panel per boundary under the stated task rules.

[The safety margin on the successful side](FAULT_MARGIN.md) interpolates between linear and fourth-power panel sizes.
