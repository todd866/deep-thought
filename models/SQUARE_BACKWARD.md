# When does reversing the cue stop helping?

Use the [four-pair experiment](SQUARE_LIFT.md), with Bob restricted to at most two final replies per question conditional on shared coins. Bob still has an arbitrary finite measurement on site 1 and can use its outcome to choose any three equatorial spectator axes. Give Alice any legal replies. From measuring block 34 before 12 with one sign of feedback all the way to an arbitrary joint measurement of her four qubits, her team's optimal win probability is the same:

$$\max\{(7+\sqrt{1+c²})/9, (12+3\sqrt3 c)/18\}.$$

The [reverse four-cell plan](SQUARE_LIFT.md#reverse-the-sign) and the [simultaneous six-cell plan](SQUARE_AZIMUTH.md) attain these branches. Thus for 0 < c < 12√3/23 ≈ 0.903679 the reverse order strictly improves the forward optimum. At larger correlations the six-cell cycle already attains the ceiling. The forward plans use at most two replies, so this comparison keeps Bob's reply budget fixed. More replies for Bob in the reverse game remain open.

## A qubit in each complementary pair

The state is a mixture over the eight pairs of complementary words. On each side give the pair label for free. In the basis of a word and its complement the shared state has diagonal entries 1/2 on |00⟩,|11⟩ and coherence ±c/2 between them. Both marginals are uniform. Up to a reflection of transverse coordinates, qubit correlation on traceless observables has matrix T=diag(c,c,1). Alice's effects compress to arbitrary qubit effects.

Bob's binary observable in each sector lies in the [two-direction coordinate body](SQUARE_AZIMUTH.md#the-coordinate-body). Indeed his first effect has normalized diagonal 1±z and complex off-diagonal u with |u|² ≤ 1−z². The three equatorial readings have equal diagonal weights and their product multiplies the off-diagonal by a sign and a unit phase. Fixing two of the three readings leaves a fair last sign in normalized trace. The two possible outputs either coincide, contributing only to I,Z, or differ, contributing only to the transverse plane. For a linear objective with coefficients f,g and transverse norm H this gives the same pointwise bound max(|f+gz|,H√(1−z²)) as in the [support proof](SQUARE_GOLD.md#why-these-measurements-suffice-for-the-optimum). The phase may depend on the first outcome. Only containment is used.

Thus by separate linearity each binary column can use a signed I or Z axis or a curve point with coefficients ±p on I and Z and transverse length t, where p=(1−t²)/2. For Alice a binary sign can be taken constant or traceless projective by diagonalizing the contraction and sampling signs for its eigenvalues.

## A sharper three-target estimate

For three vectors bⱼ of norm at most one, take any distribution on the four legal triples s of a given parity. **The variance of ∑sⱼbⱼ is at most four.** This improves the estimate of six in the [one-sided argument](ONE_PAIR.md#allow-one-player-any-qubit-measurement).

For fixed probabilities the variance is convex in each vector separately, so a maximum exists on unit vectors. Holding two fixed, dependence on the third unit vector is affine because its squared norm is fixed. Choose a maximizing third direction in the span of the other two, even when the linear coefficient vanishes. The four sums are now coplanar. Omit any one triple s. The other three sums lie within distance two of the negative of its sum, since each agrees with s in exactly one coordinate.

For completeness the smallest enclosing disk of all four has its center in the convex hull of its boundary points. Otherwise a small move toward that hull would shrink the radius. At most three boundary points suffice to express the center as a convex combination, by eliminating an affine dependence. Their weighted mean square distance to any other center is at least the squared radius. Since those three admit a radius-two disk, the whole disk has radius at most two. Variance minimizes mean squared distance over centers. Equality occurs with three identical unit vectors and equal mass on sums 3b and −b.

## Reduce to cycles

Use the [fixed-entry and leaf replacements](SQUARE_ASYMMETRIC.md#reduce-the-layout). For the remaining layout 0,3,3 with one fixed row, relax Bob's three binary observables to arbitrary qubit contractions just for this layout. Decompose them into deterministic or traceless projective observables. A deterministic column allows Alice to match it and leaves at most a four-cycle. Otherwise, on each fully varying row the three targets are traceless vectors of norm at most one after T. Alice's outcome-conditioned Bloch vectors have mean zero and length at most one. Subtract the target mean and apply Cauchy–Schwarz and the variance estimate. Each row contributes at most two correlations, so the total is at most seven.

For binary lines the [path argument](SQUARE_AZIMUTH.md#why-arbitrary-reply-pairs-reduce-to-cycles) leaves only frustrated cycles. Four edges give at most 2√(1+c²). Indeed for projective directions the sum and difference on one side are orthogonal with squared lengths summing to four. The sum of squared T norms of two orthogonal unit directions is at most 1+c². Cauchy–Schwarz gives the bound. An identity setting removes the cycle. Adding five certain cells proves the first branch.

## The six-edge upper bound

A constant setting opens the cycle into a path. Otherwise take Alice's three directions traceless. Optimize each by aligning with the signed sum of its two neighboring transformed Bob vectors. The scalar coordinates drop out. Each Bob curve gives a vector of length √(p²+c²t²) ≤ max(1/2,c), by convexity of its squared length in t². Bob's other possible vector is ±Z.

* Three curves give at most 3√3 max(1/2,c) by the [signed cycle inequality](SQUARE_AZIMUTH.md#cycles-entirely-on-the-curve), scaling the Bob side only.
* For one Z and two curves, bound the edge sum between the curves by their two lengths. Each curve then contributes at most √((1+p)²+c²t²)+√(p²+c²t²) ≤ √(1+c²)+p+1−p. The first term uses the triangle inequality and the second uses t²=1−2p. This gives 2+2√(1+c²).
* For two Z directions their shared Alice setting contributes either zero or two. In the latter case frustration leaves the sum and difference against the remaining curve, bounded by the four-edge calculation. In the former the other two settings total at most four. Three Z directions are collinear and obey the classical ceiling.

Adding three certain cells and normalizing gives the claim. [Tests](test_square_backward.py) check the triple geometry, equality example, sampled signed cycles and the [crossover calculation](square_backward.py). The upper bound is written mathematics.
