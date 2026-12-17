# When the density floor is forced, and what happens without it

Consider probability densities on the unit d-cube, d ≥ 2 fixed, with
all proper coordinate marginals uniform. The target is W₂ error δ.
Assume a common Euclidean Lipschitz constant L > 0.

* For fixed L < 2 the optimal worst-case bit length has order δ^(−d/2).
* For sufficiently large fixed L depending on d it has order δ^(−2d/3),
  even restricting to smooth, everywhere positive densities with no
  common positive floor.

The [critical case and every L > 2](CRITICAL_JOINT.md) are treated in a follow-up paper argument.
The larger exponent is specific here to quadratic transport cost.

## Why the earlier floor follows at L = 1

Fix all but one coordinate. Along the remaining line the density
integrates to one by the uniform marginal and continuity. Hence

    |f(x)−1| ≤ L ∫₀¹ |x_i−u| du = L (x_i²+(1−x_i)²)/2 ≤ L/2.

At L = 1 this gives both bounds in [Smooth joint](SMOOTH_JOINT.md).
For any fixed L < 2 the same proof uses floor c = 1−L/2. Multiply
the detail precision steps there by min(1,c), ensuring all intermediate
densities stay above c/2. The line transport constant then depends on c.
The smooth lower construction can scale its amplitude by min(1,L).

## Low mass raises the cost of moving a hidden correlation

Choose a smooth g on [0,1] with mean zero, |g| ≤ 1, identically one on
[0,1/4]. For example smoothly transition from one to minus one between
1/4 and 3/4 with antisymmetry around 1/2. Use the base density

    f₀(x) = 1 − (1−1/m) ∏ g(x_i).

It has every proper coordinate marginal uniform and is exactly 1/m on
the cube U = [0,a]^d, a = 1/4. Partition U into N = m^d cells of side
h = a/m. Let ψ be the smooth product of zero-integral bumps in Smooth
joint, supported strictly inside the unit cube, with |ψ|, ‖∇ψ‖ ≤ 1
and A = ∫ψ² > 0. In cell j add σ_j ψ(x/h−j)/(2m) with independent signs.
All laws have density at least 1/(2m), the same uniform marginals, and
Lipschitz constant at most √d ‖g′‖∞ + 1/(2a), independent of m.

For two masks differing in H cells use the test function h σ_j ψ(x/h−j)
on those cells, zero elsewhere. It is 1-Lipschitz and its mean gap is
D = A a^(d+1) H/(m² N). For any coupling the test difference vanishes
unless at least one point lies in U, an event of probability at most
2a^d/m ≤ 3/m. Cauchy–Schwarz gives D² ≤ (3/m) E|X−Y|². Hence

    W₂ ≥ (A a^(d+1)/√3) (H/N) m^(−3/2).

Taking δ at most one eighth of the prefactor times m^(−3/2) forces
record fibres to have Hamming diameter at most N/4. The previous
[ball count](QUANTILE_RECORD.md) gives Ω(m^d) bits. Taking m of order
δ^(−2/3) proves the claim. Uniform positivity for each individual law
does not supply a common transport constant.

## Matching upper bound for arbitrary nonnegative L-Lipschitz densities

Let b = 2^d. As in Smooth joint use dyadic leaf averages to depth D.
Replacing f by this histogram costs at most d√d L 8^(−D) in squared
W₂. Indeed the L1 discrepancy is at most √d L 2^(−D), and only excess
mass within each leaf must move, by at most its diameter.

For each parent at level j < D, side h = 2^(−j), put r = D−j. Round its
first b−1 child-minus-parent density details to multiples of η_j/b,
where η_j = h 16^(−r). Balance the last detail by zero sum. Every
detail error is at most η_j. Since the details are bounded by L√d h,
this takes O_{d,L}(r) bits per parent, hence O_{d,L}(2^(dD)) total.

On decoding, add these details to the already decoded parent density.
Clip negative entries to zero and scale the positive entries down to
restore the sibling total, using all zeros for zero total. Against any
nonnegative target, clipping saves exactly the removed negative mass in
L1, and rescaling spends at most that much. Thus the integrated absolute
histogram discrepancy at level j+1 satisfies E_{j+1} ≤ E_j + η_j, E₀ = 0.

Match common mass in each leaf, then match remaining surpluses and
deficits among siblings and continue upwards. Each child has only its
net imbalance left when its parent is processed. Thus the cost at level
j is at most d 4^(−j) E_{j+1}/2. Summing and exchanging the finite sums
gives at most

    (2d/3) Σ_{j<D} 4^(−j) η_j = (2d/3)(8^(−D)−16^(−D)).

By the W₂ triangle inequality total error is O_{d,L}(2^(−3D/2)).
This proves the upper order with no marginal assumption. The decoder
may output a histogram. Access to exact joint cell averages is assumed.

[Lean](ThinJoint.lean) checks scalar floor implications, sibling repair,
the geometric budget and localised cost algebra. The integral estimates,
couplings and counting are paper proofs. The [codec](smooth_joint.py)
selects this version when both ends pass the same positive integer lip
bounding L. [Tests](test_thin_joint.py) include zero-density regions,
non-dyadic rounding errors and exact sibling repair checks.
