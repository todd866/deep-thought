# Can the visible bits replace one private bit?

In [Balanced Runs](BALANCED_RUNS.md) one direction bit sufficed to sample
the distinguishable histories uniformly. The comparison there allowed
independent direction choices and independent uniform label shuffles.
Here the controller may inspect **every named bit**, bias label choices,
and correlate the next direction and the next labels in arbitrary ways.

At each equal-count boundary the conditional law of the next layer given
the complete past must depend only on the current labelled snapshot.
Allow an arbitrary fresh random kernel for the entire three-write layer.
This includes all policies using just the visible bits at each write.
It excludes feedback from the separate run-list recorder, a shared hidden
seed and a direction register carried across the boundary.

Let U be uniform on the B balanced run lists of k layers. For any such
visible-only controller with list law Q and n = floor(k/2),

    TV(U,Q) ≥ 1 − (224/225)^n,
    log₂ B − H(Q) ≥ 2n log₂(225/224).

Thus **one private bit is necessary and sufficient for exact uniformity
for k ≥ 2**, even allowing private state to be replaced by clever choices
of which visible labels to write. At k = 1 no memory is needed. The
constants are conservative. At 2,100 layers TV exceeds 0.99 and the
entropy deficit exceeds 13 bits. This compares distributions over the
whole run list. It says nothing about a speed or energy advantage.

## A test readable from the list alone

Pair layers 1 and 2, then 3 and 4, and so on. For each pair report its
two directions. If they agree, also report the labelled snapshot X
between them. This is possible even though a run stores only an unordered
set of labels. The bank word is readable by expanding each run by its
size. Clockwise layers read ABC and counterclockwise layers CBA. At equal
directions the middle cut separates runs, so their sets determine X.
At a reversal discard X because the merged pair hides which bit came
first. No earlier pair needs any data from a later pair to form its
report, even where a run straddles two pairs.

## One pair, conditional on all previous reports

Fix a common positive-probability report prefix. Under U use the exact
sampler with independent shuffles. The first direction of this pair
is positive with probability t in {1/3,1/2,2/3}. Conditional on the
prefix the intermediate label set has some law w independent of the
two directions. Indeed the report prefix fixes previous directions,
and its snapshot constraints involve only those initial segments of
the shuffles selected by these fixed directions. Write aₓ,bₓ for the
two equal-direction cells (++ and −−) reporting x. Then

    aₓ = (2/3)t wₓ,     bₓ = (2/3)(1−t) wₓ,
    (√aₓ + √bₓ)² ≥ (17/15)² wₓ.

Under Q let mₓ be the middle snapshot law and let uₓ,vₓ split that
mass by first direction. Given x, the second direction has some conditional
probability pₓ (possibly zero or one), independent of the first direction
and earlier reports. Thus the corresponding cells cₓ,dₓ satisfy

    cₓ = uₓ pₓ,     dₓ = vₓ (1−pₓ),
    (√cₓ + √dₓ)² ≤ uₓ + vₓ = mₓ.

The second inequality is Cauchy–Schwarz. This is where the private-memory
restriction matters. Let A and C be the vectors of these root sums.
Then ‖A‖₂ ≥ 17/15 and ‖C‖₂ ≤ 1. By the triangle inequality the squared
distance between them is at least 4/225. Combining each pair of cells
increases the squared distance of the square roots by at most a factor
of two. Including the reversal cells therefore gives squared root
distance at least 2/225 for the full conditional report distributions.
Their affinity (sum of geometric means) is at most 224/225.

## Accumulation and cost

For any two transcript laws, expand their affinity over the common
prefixes of length n−1. Each prefix contributes the geometric mean of
its two probabilities times the conditional affinity of the last report.
Prefixes of zero weight contribute nothing. Iteration bounds the full
report affinity by (224/225)^n. Combining outcomes cannot decrease
affinity by Cauchy–Schwarz, so the same upper bound holds for the
underlying lists. The overlap is at most affinity. Jensen applied under
Q to log₂ √(U/Q) gives log₂ B − H(Q) ≥ −2 log₂ affinity.

The absolute entropy loss grows at least linearly while the available
entropy grows on the order of k log k. Near-optimal *fractional* entropy
and near-total statistical distinguishability can coexist.

## Checks

[Lean](LabelMemory.lean) checks both root-sum bounds, the local quadratic
inequality and its summation to the conditional affinity cap.
The observation, conditioning and iteration arguments are on paper.
[Audit](check-label-memory.sh). [Tests](test_label_memory.py) check the
[decoder](label_memory.py) through seven layers, enumerate both laws for
a two-layer example with biased label choices and exercise the numerical
bounds.

[Noisy private memory](NOISY_DIRECTION.md) gives the exact reliability threshold and parallel cell requirements.
