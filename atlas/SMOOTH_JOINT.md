# Hidden correlations with a shared gradient bound

Fix d ≥ 2 and the unit cube with Euclidean distance. Assume a probability
density f between 1/2 and 3/2 with Lipschitz constant ≤ 1. The worst-case
number of retained bits for W₂ error δ has order δ^(−d/2) as δ → 0.
This remains true for smooth inputs with every proper coordinate marginal
fixed to uniform, even when these marginals are available to the decoder.
Constants depend on d. The upper bound controls the maximum displacement
in an explicit coupling and the lower bound uses mean displacement, so
the same order holds for every Wasserstein order from 1 to infinity.

The [unrestricted smooth family](HIDDEN_JOINT.md) required order δ^(−d).
The difference is uniform control of how rapidly density can change.
This is a model of joint distributions. It does not establish any
regularity property for a fluid or oscillator flow.

## Lower bound

Use the smooth construction in Hidden joint. Choose ψ a nonzero product
of zero-integral smooth bumps supported inside the unit cube, rescaled
so |ψ| ≤ 1 and ‖∇ψ‖ ≤ 1. Set A = ∫ψ². In each cell of side 1/m with
index j set

    f_σ(x) = 1 + σ_j ψ(mx−j)/(2m),   σ_j ∈ {−1,1}.

All perturbations vanish near cell boundaries. Every proper coordinate
marginal is uniform, the density bounds hold and the gradient is at most
1/2 everywhere. On cells where two sign masks differ take the test function
σ_j ψ(mx−j)/m, zero elsewhere. Its Lipschitz constant is at most one.
For N = m^d cells and H differing signs the mean difference is A H/(m² N).
This lower bounds mean displacement in every coupling. At error ≤ A/(8m²),
two masks sharing a record can differ at most N/4 times. The
[Hamming count](QUANTILE_RECORD.md) gives at least 0.1887 N bits.
Take m = floor(√(A/(8δ))) for sufficiently small δ.

## Local transport estimate

On a cube of side h add a bounded mean-zero correction e to density g.
Let e_i be the uniform conditional average of e given the first i
coordinates, so e_0 = 0 and e_d = e. Suppose all g + e_i ≥ 1/4.
In step i the difference e_i − e_(i−1) integrates to zero along every
line parallel to axis i (almost everywhere), since averaging over that
coordinate removes it. Thus the two densities have the same line mass
for each choice of the remaining coordinates.

Match unnormalised cumulative masses on each line. The respective
cumulative functions differ by at most 2h ‖e‖∞, and the target increases
by at least 1/4 times distance. Therefore each matched point moves by
at most 8h ‖e‖∞. These line maps are measurable by monotone inversion
and preserve the desired masses by one-dimensional substitution. Across
all coordinates the displacement is at most 8d h ‖e‖∞. This argument
allows discontinuous densities. For piecewise constant corrections
the line maps may be taken piecewise linear when g is also piecewise constant.

## The record

Write b = 2^d and choose depth D. First replace f by its exact averages
on the side 2^(−D) leaves. Within each leaf the correction has magnitude
at most √d 2^(−D). Average f successively over
one coordinate at a time within each leaf. Every intermediate stays in
[1/2,3/2], each change is at most the leaf oscillation, and each line
mass is preserved. Cumulative matching costs at most 2d√d 4^(−D).

The exact histogram equals 1 plus the sum of child-minus-parent density
averages on the path to each leaf. For a parent at depth j < D put
h = 2^(−j), r = D−j. Round the first b−1 differences to multiples of
q = h 8^(−r)/(16b) and infer the last by zero sum. The resulting
error e on that parent has zero mean and magnitude ≤ h 8^(−r)/16.
Across all levels the summed sup errors are at most Σ_j 2^(−j)/16 ≤ 1/8.
All partial corrections, including intermediate coordinate averages,
therefore retain the required floor. Apply the local estimate separately
in disjoint parents at each level. The total extra displacement is at most

    (d/2) Σ_{j=0}^{D−1} 4^(−j) 8^(−(D−j)) = (d/2)(4^(−D) − 8^(−D)).

Each unrounded difference has magnitude ≤ √d h. Thus signed integer
indices fit in [−U,U] for U = ceil(√d) 16 b 8^r. Storing each offset
index in bit_length(2U) bits costs at most (2d+9)r per index. Summing
remaining depths as in [Hidden joint](HIDDEN_JOINT.md) gives at most
2(b−1)(2d+9)b^D bits. Choose the smallest D with
(2d√d+d/2)4^(−D) ≤ δ. This construction assumes access to joint cell
averages and permits the output to be a histogram.

## Evidence

[Lean](SmoothJoint.lean) checks the cumulative matching inequality,
intermediate floor estimates, balancing and error series. The coupling
construction and entropy bounds are paper arguments. The [rational
codec](smooth_joint.py) takes exact leaf density averages in recursive
child order. Its input checks are necessary local tests, not a certificate
of an underlying Lipschitz density. [Tests](test_smooth_joint.py) exercise
affine densities, per-level error bounds, mass and record lengths.
