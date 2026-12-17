# A smooth record with a twisted hidden state

A label can return to its original readings while a continuously tracked state ends on the other branch. In the [vector payoff model](SQUARE_MATCHING.md), a fixed pattern of omitted pairs realizes the double cover $S^{d-1}→ℝP^{d-1}$ for every $d≥2$. Every recorded pair remains distinct and acute. The obstruction is global. Local decoding has no singular point on the constructed record manifold.

## A fixed observation rule

Use orthonormal axes $h,f$ and a transverse $ℝ^d$ with basis $e_i$. Fix $0<a≤1/16$ and write
$$L(t,v)=(h+atf+av)/\sqrt{1+a^2(t^2+‖v‖^2)}.$$
For a transverse unit vector $u$, set $P=I-uu^T$. Use the following labeled directions.

| Label | Direction |
|---|---|
| Reference and tag | $h$ and $L(1,0)$ |
| Probe $i$ | $L(0,e_i)$ |
| Moving anchor $i$ | $L(2+i/(d+1),Pe_i)$ for $1≤i≤d$ |
| Hidden line | $L(4,u)$ |

Record every expected pair payoff except those between the hidden line and the probes. All directions stay within $\arctan(a\sqrt{17})$ of $h$. Their pairwise angles are below $π/2$. Normalization preserves the ratios to the $h$ component, so differing tags ensure distinctness even when $Pe_i=0$. The probes and reference are distinct as well. The scores are therefore smooth. This is a kinematic family of configurations. No dynamical selection law is assumed.

## Identifying the fibre

Use positive oriented representatives in the cone. Since the payoff determines positive dots, all reference, tag and probe dots fix a spanning frame up to common orthogonal action. Work in that frame. Dots with it determine every moving anchor. Explicitly, for anchor $A_i$ and probe $B_j$,
$$P_{ji}=\frac{\sqrt{1+a^2}(A_i·B_j)/(A_i·h)-1}{a^2}.$$
Hence the record recovers $uu^T$ smoothly. Conversely the recorded hidden dots depend only on $P$ because $u·Pe_i=0$. The rank-one projector representation of projective space thus has a smooth inverse on the record image.

Even if the unknown hidden vector is allowed to vary freely among unit vectors in the cone, its measured dots with $h$ and the tag fix its first two components. Unit length fixes the transverse norm. The moving anchors force the transverse part to be perpendicular to the image of $P$. This leaves exactly $L(4,u)$ and $L(4,-u)$. Their $h$ components have the same positive sign, so these are distinct lines. No common orthogonal change of frame exchanges them while fixing the labeled spanning frame. The space of completions is a sphere, parameterized continuously in both directions by the signed transverse unit vector.

## The obstruction and a way to observe it

Where $(uu^T)_{ii}>0$, normalize column $i$ to choose the representative with positive $i$-th coordinate. These local choices cover the whole record manifold. Now set $u(t)=(\cos πt,\sin πt,0,…,0)$, $0≤t≤1$. The record closes. A continuous choice $v(t)$ from the two branches has $u(t)·v(t)∈\{-1,1\}$, so its sign is constant. Consequently $v(1)=-v(0)$. A continuous function of the instantaneous record would have to give the same value at both ends. This is a contradiction to that extra requirement, with no inconsistency in the underlying mathematics.

One continuous additional real observable cannot distinguish the branches everywhere. Subtract its values on the two lifts along the loop. That continuous difference changes sign and must vanish somewhere. For the specified probe scores, any fixed proper subset fails when $u$ points along an omitted coordinate. All $d$ succeed. If the probe can be selected after reading the record, **one query suffices**. Choose an index maximizing the diagonal of $uu^T$, so $|u_i|≥1/\sqrt d$. This choice can switch discontinuously at ties.

The two predicted probe dots differ by $2a^2|u_i|/\sqrt{(1+17a^2)(1+a^2)}≥a^2|u_i|$. Both dots exceed $0.9$ and both sines are at most $6a$ by the angle bounds. Rationalizing as in the [score margin proof](SQUARE_RESIDUAL.md#from-dot-gap-to-payoff-gap) gives a score gap at least $a/(200\sqrt d)$. This is a bound for the extra probe conditional on the exact initial record.

A remembered initial branch also suffices for tracking continuous motion. For discrete observations the [tracker](square_cover.py) chooses the nearest lift. It is correct when true consecutive transverse directions have positive dot. An orthogonal step is ambiguous and a larger unobserved turn can alias. The [tests](test_square_cover.py) check a reversal and return, probe blind spots and adaptive margins. [Lean](SquareCover.lean) verifies the intermediate-value step, abstract no-section theorem and continuous scalar obstruction. The identification of the geometric family with the cover is a written proof.

The topology here is the classical projective double cover. This construction demonstrates one mechanism by which a smooth observation rule loses a global choice. It does not establish that physical measurement or cognition uses this mechanism.

### Sampling a noisy loop

Suppose each measured line is within angular error e ∈ [0, π/4) of its true line. Let B bound the spherical distance between successive true oriented samples. For a known starting sheet the nearest sign is guaranteed correct when **B + 2e < π/2**. The correctly oriented measurements are at most B + 2e apart by the triangle inequality. The other sign is at the supplementary angle. Even outside that guarantee, an observed acute or right angle φ between lines forces the nearer choice if φ + B + 2e < π and the data satisfy the promises. If φ > B + 2e, the promises fail. For a closed true loop the endpoint dot sign of tracked measurements gives the return sign since 2e < π/2.

Equality already permits two different returns. On a circle in radians, compare the two lifts

    0 →  e →  π/2 − e →  π/2 → π
    0 → −e → −π/2 + e → −π/2 → 0

Both admit the same measured lines at angles 0, 0, π/2, π/2, 0 modulo π. The middle crossing has length π/2 − 2e. Subdivide every other segment equally on both paths as needed to respect B. Hold the reading at 0 on approach and π/2 just after crossing, then measure the common final projected arc exactly. Thus even knowing the initial orientation and exact endpoints as lines cannot determine the return at this threshold.

[Lean](SquareCoverNoise.lean) checks the two distance comparisons, crossing arithmetic and an auxiliary column estimate. The loop construction and induction over samples are written arguments. The error bound here concerns angles, so applying it to raw game scores requires a separate calibration.

### From scores to angles

For known labels and scale a, the worst-case absolute error per observed payoff compatible with guaranteed recovery of loop parity scales as **a/d** for true steps bounded by π/4. Errors may vary by pair and time. The constants below leave a gap.

**Recovery.** Suppose ε ≤ a/(5000d). Each direction lies within arctan(√17 a) of h, so every pair sine s lies in [0,min(0.6,10a)] and cosine c ≥ 0.8. Clip the observed value of 8(score − 1/2) − √2 to the corresponding interval for √(1+s). Squaring and subtracting one gives sine error ≤ 24ε. Differencing squared sines and dividing by the sum of cosines gives cosine error ≤ 300aε.

In the column formula for uuᵀ, each cosine ratio has denominator ≥ 0.8. The entry error is at most
300√(1+a²)(1/0.8 + 1/0.8²) ε/a < 1000 ε/a for positive ε, and zero for exact data.
Thus each column has Euclidean error at most E = 1000√d ε/a. Some true column has length ≥ r = 1/√d. Select the longest estimated column. Its length is ≥ r − E and its component perpendicular to u is ≤ E. Since 5E ≤ r, its angle to the true line has sine ≤ 1/4. The sampling bound now applies since arcsin(1/4) < π/8. The [decoder](square_cover_noise.py) illustrates the real-arithmetic argument in floating point. It assumes the error promise and does not certify roundoff.

**Indistinguishability even with continuous sampling.** For d ≥ 8 put m = floor(d/2). Take unit p and q constant positive on disjoint supports of size m and zero elsewhere. Compare the constant lift p with u(t) = p cos(πt) + q sin(πt) on [0,1]. Their final signs differ. Report the constant record of p for both.

Every coordinate has magnitude ≤ 1/√m. Before normalization each recorded dot changes by ≤ 2a²/m because P² = P and Pu = 0, and each squared length changes by ≤ a²/m. The hidden-to-probe omissions are essential. Normalizing costs at most another a²/m in dot error. Along linear interpolation of both squared lengths and the dot, the two-by-two Gram matrix stays positive semidefinite. The absolute normalized dot stays ≤ 1, so each squared-length derivative contributes at most half its change. Thus 3a²/m bounds the normalized dot change.

Every varying pair involves an anchor. Against a non-anchor the h,f area minor before normalization is ≥ a by tag separation. Between anchors the h-transverse area has norm a‖P(eᵢ−eⱼ)‖ ≥ a√(2−4/m) ≥ a. Norm products are ≤ 1+17a² < 2, so each relevant sine is ≥ a/2. Since |Δs| = |Δc| (c₁+c₂)/(s₁+s₂), the sine difference is ≤ twice the cosine difference divided by a. The payoff changes by at most 1/16 of that sine difference, giving ≤ 3a/(8m) ≤ a/d since 3d ≤ 8m. No sampling frequency resolves the two histories under this error budget.

The [tests](test_square_cover_noise.py) exercise both regimes. Lean checks the scalar column estimate above. The score bounds are written proofs for this observation model, with no assumption of independent noise or of a physical realization.

### Fixed sensors and a balanced control

A fixed additive offset preserves any difference between two times in an exact channel. A fixed rounding rule can erase the entire half-turn. Center a uniform grid separately on each initial score and round to the nearest multiple of 2a/d relative to that center. No later recalibration is needed. Since d/m ≤ 9/4, the preceding score drift bound is at most (27/32)(a/d), strictly inside the initial bin. This holds at every time. Centering matters. A grid boundary through a starting score need not work.

The [software control](test_square_cover_control.py) used a = 1/20, dimensions 8, 9, 16 and 33, four seeded coordinate permutations each, nine readings per path and both labels per pair. In each condition the scoring rule saw only the measured sequence.

| Measurement | Decision | Correct out of 32 |
|---|---|---:|
| Fixed per-channel additive offset, otherwise exact | Any change implies half-turn | 32 |
| Fixed centered rounding | Nearest-sign decoder applied to displayed values | 16 |
| Bounded jitter up to a/(5000d) | Nearest-sign decoder | 32 |

The change test distinguishes these two paths only. General motion need not reverse the lift. The coarse decoder has no fine-error guarantee, but both inputs are identical, so any randomized rule has expected accuracy 1/2 under equal priors. The [Lean lemmas](SquareCoverControl.lean) check additive cancellation, equality given the bin and drift conditions, and balanced accuracy. This is a synthetic control with designed inputs, not participant data.

### Random grid placement changes the conclusion

Keep the previous grid width w = 2a/d and the same balanced pair of paths. Choose each grid boundary offset uniformly modulo w once, then hold it fixed over time. If a channel spans R from its smallest to largest sampled value, it stays constant with probability max(0, 1 − R/w). A boundary inside the span separates the extrema. Independent offsets give the product of these probabilities. With one shared offset, subtract the union length of the spans modulo w from w and divide by w. Ties have probability zero.

[Computing these lengths](square_cover_grids.py) for the nine readings at a = 1/20 gives the following probabilities of missing the half-turn. These are floating-point evaluations over grid placements, not counts of random trials.

| d | Independent offsets | Shared offset |
|---|---:|---:|
| 8 | 0.12492 | 0.53405 |
| 16 | 0.000559 | 0.11683 |
| 32 | 4.96 × 10⁻¹³ | 0.03689 |
| 64 | 1.52 × 10⁻⁴⁸ | 0 to numerical precision |

**Independent-offset bound.** Include t = 1/4 and 3/4. For each probe in the first block and anchor in the second, the unnormalized dot changes by a²/m between these times. The two norms are unchanged because each squared coordinate is unchanged. Their product is at most 2, so the cosine gap is at least a²/(2m). The sum of cosines is at least 1.6 and the sum of sines at most 20a. Thus the sine gap is at least a/(25m). Dividing by at most 24 in the payoff formula gives R ≥ a/(600m), hence R/w ≥ 1/600. [Lean](SquareCoverGrid.lean) checks the normalized scalar inequalities giving the score gap and the 1/600 crossing bound. The geometric estimates and the link from the offset distribution to probabilities are written arguments. There are m² such channels. Independence gives a miss probability at most (599/600)^(m²), even if more readings are added.

The dimension effect now runs in two directions. A worst-case choice of thresholds hides the entire path, while many independently placed thresholds reveal motion with high probability at this same spacing. Detection alone does not identify the return sign for arbitrary paths. The [tests](test_square_cover_grids.py) check wrapped, overlapping and disjoint intervals and the bound on sampled examples.

### How much independence is needed?

Let M(k) be the probability that the first k channels all miss the motion. The [Lean proof](SquareCoverGrid.lean) of `survivors` starts at M(0) = 1 and requires M(k) − M(k+1) ≥ M(k)/600. This avoids conditioning on a zero-probability event. After N such channels, M(N) ≤ (599/600)^N. The theorem `factorized` derives the bound for N = m² when each detection probability is at least 1/600 and each channel is independent of the event that all previous channels missed. Full mutual independence suffices.

For a dependent example, draw independent uniform grid offsets up to and including the first detection, then reuse the detecting offset on every later channel. Hold each selected grid fixed across the two frames. The probability of no detection is unchanged because the rule only changes offsets on trials already detected. This adaptive example concerns sequential analysis of stored frames.

Conversely, duplicating one channel with its exact grid gives the same marginal sensitivity on each copy. If the original detects with probability p strictly between zero and one, M(k) = 1 − p for every positive k. Counting copies as independent sensors would predict a spurious gain. To test the weaker condition, measure newly detected cases among the trials still missed at each prefix.

### A shared grid that cannot hide this motion

At d = 64 and a = 1/20 the zero above is exact. For every common boundary offset modulo 1/640, at least one recorded channel changes between t = 0 and t = 1/2. This rules out a missed half-turn in this particular comparison even with arbitrary tie breaking. The earlier centered grids use a different offset for each channel.

The [certificate](square_cover_certificate.py) uses only pairs of anchors and pairs of an anchor with an axis, tag or probe. At both times the active block has 32 entries, so uuᵀ has entries 1/32 inside the block and zero elsewhere. Thus squared cosines are rational. Enclose each square root by rounding down with integer square root and adding one unit in the last place for the upper endpoint. For each channel take the open interval between the upper bound of the lower reading and the lower bound of the higher reading. Every boundary strictly inside forces a change. Reduce these intervals modulo the grid width and merge with strict overlaps. The union contains the closed interval from zero to one width. Run `python3 -m unittest models.test_square_cover_grids` to replay the rational check and compare every enclosed pair against the floating-point model. Failure to cover would be inconclusive.

### Pairwise independence leaves a collective blind spot

For N = 2^k − 1 channels, draw one uniform k-bit seed. Each channel gets a different nonzero binary linear form of the seed, evaluated modulo two. Every pair of forms has rank two because the only nonzero scalar is one. Every bit pair therefore takes each value with probability 1/4. Yet the all-zero seed makes every bit zero with probability 1/(N+1).

To realize this with fixed grid offsets, choose two frames in advance. In each channel let x be the absolute score difference divided by grid width, with x ≤ 1/2. Place the crossing arc inside a semicircle of boundary phases labeled one. Draw a uniform offset inside the half selected by the bit, using independent jitter across channels once and retaining the offsets across both frames. Each offset is uniform, and every pair has product law by conditioning on its bits. The zero seed always misses up to null boundary ties. Given any seed, multiply 1 − 2x over its ones to obtain the conditional miss probability. This construction depends on the chosen comparison.

The [calculation](square_cover_pairs.py) takes the first 1,023 of 1,024 cross-block probe-anchor pairs in row order at d = 64, a = 1/20, width 1/640 and times 1/4 and 3/4. Enumerating all 1,024 seeds and integrating out jitter gives miss probability 0.000976566 versus 4.32048 × 10⁻⁹ for independent offsets. These floating-point values describe different joint laws with identical two-channel distributions. The [tests](test_square_cover_pairs.py) check all pairs through k = 6 and the separation in this example.

For x = 1/2 throughout, the construction attains the largest possible miss probability for pairwise independent fair detectors. The hit count X has mean N/2 and second moment N(N+1)/4 by expanding the square. Thus the expectation of (2X − N − 1)² is N+1, and a miss contributes (N+1)², bounding its probability by 1/(N+1). Every nonzero seed has exactly (N+1)/2 hits, attaining equality. [Lean](SquareCoverPairs.lean) verifies the finite weighted moment inequality assuming those moments. The bit and grid constructions are written arguments. The actual score example has smaller spans, so the fair-detector upper bound does not apply there.

### Every proper subset can agree

Consider N ≥ 2 channels with normalized spans xᵢ in [0,1]. Choose fair bits uniformly subject to one global parity, even in one model and odd in the other. Dropping any bit gives a bijection onto all remaining bit strings, since the missing bit is forced. Thus even an observer who knows the full joint law of every N−1 offsets cannot distinguish the models. This applies to one draw of the array, with independent fresh draws across repetitions.

For each channel rotate the phase circle so its miss arc starts at zero and has length 1−xᵢ. The bit selects the lower or upper half and independent uniform jitter fills that half. The conditional miss probabilities are min(1,2(1−xᵢ)) and max(0,1−2xᵢ). Their half-sum is 1−xᵢ and their half-difference is min(xᵢ,1−xᵢ). Expanding products with the parity indicator gives

    P(all miss | even or odd) = ∏(1−xᵢ) ± ∏ min(xᵢ,1−xᵢ).

One side of this interval is always sharp among laws matching independent uniform offsets on every proper subset. Subtract the independent hit/miss table from any such table. Summing over either outcome of any single channel gives zero at each fixed setting of the others. Neighboring cells therefore have opposite deviations of equal magnitude. The cell selecting the less probable outcome in every coordinate has baseline mass ∏ min(xᵢ,1−xᵢ). Nonnegativity bounds the deviation in its negative direction only. The rotated half-grid construction realizes that magnitude in both directions, but the other direction may allow more.

At half-width in every channel all cells have equal baseline mass, so both limits are exact. Odd parity forbids silence, even parity gives 2^(1−N). The largest absolute difference then shrinks exponentially. Higher-order ambiguity can persist while its practical effect becomes small. [Exact enumeration](test_square_cover_pairs.py) checks the [formula](square_cover_pairs.py) and all one-bit deletions for N = 2 through 8.

[Lean](SquareCoverParity.lean) now checks the binary core for arbitrary lengths. The completion counts for the two parity classes agree on every partial pattern with at least one missing bit (`proper`). Both classes contain 2ⁿ words at length n+1 (`size`), but the all-zero observation has one even completion and no odd completion (`silence`). Dividing these counts by the common class size yields the half-width probabilities. The uniform jitter interpretation of interval lengths remains a written argument.

### What survives noisy local measurements?

For a nonempty array of independent fair bits conditioned on parity, let (uᵢ,vᵢ) be the probabilities of a specified local observation given bit zero or one. Assume observations are independent given the full bit string and each depends only on its own bit. The [Lean likelihood proof](SquareCoverLikelihood.lean) expands the recursion for twice the joint probability of parity and observations. It gives the product of the local averages plus or minus the product of the local half-differences. The grid lemma supplies the factors for unequal spans above. A single equal pair cancels the parity difference for that observation. Equal probabilities for every output of one sensor erase all parity information under these assumptions.

For independent bit flips with probabilities eᵢ, a received word has conditional probability 2^(−N) times 1 ± ∏(1−2eᵢ), with plus for matching parity. Under balanced priors the best accuracy is (1 + |∏(1−2eᵢ)|)/2. Thus even complete observations can lose predictive value with dimension. For 1% flips per bit the accuracy drops from 92.54% at eight bits to 63.72% at 64. A shared flip of every bit together preserves parity exactly at even lengths, despite the same individual error rates.

### Sharp accuracy range with matched pairwise errors

Take a uniform 64-bit input and XOR it with an independent error word. Every error bit has probability 1% and every pair is independent. Even with the entire noisy word available and the error law known, optimal parity accuracy can be **anywhere from 50% to 76.32%**.

Write K for the number of flips and q for the probability K is odd. A uniform input makes the received word independent of the error word. Thus the best decision either keeps or reverses received parity, with accuracy max(q, 1−q). The first two moments satisfy E[K] = 0.64 and E[K²] = 0.64 + 64 × 63 × 0.0001 = 1.0432. For integers k ≥ 0, 2k − k² ≤ k mod 2 ≤ k. Taking expectations gives 0.2368 ≤ q ≤ 0.64, enough for the accuracy ceiling. [Lean](SquareParityError.lean) checks the integer inequalities and weighted bound from these moments.

Choose K from either row and flip a uniformly chosen K-subset. Entries are probabilities in ten-thousandths.

| Accuracy | K = 0 | K = 1 | K = 2 | K = 4 |
|---|---:|---:|---:|---:|
| 50% | 4629 | 5000 | 42 | 329 |
| 76.32% | 5616 | 2368 | 2016 | 0 |

The [exact tests](test_square_parity_error.py) check both rows. A fixed bit flips with probability E[K]/64, a fixed pair with probability E[K(K−1)]/(64 × 63). Mixing rows preserves both values and interpolates the accuracies because both q values are at most 1/2. Fully independent errors give an interior value. In this model, measuring the frequency of odd error counts resolves the uncertainty left by every pairwise check.

### How many error marginals suffice?

Keep the uniform input and independent-of-input XOR noise above. Require the joint error law on every r coordinates to match independent 1% flips. The [exact calculation](square_parity_order.py) finds both attainable extremes for each r from 1 to 64. Matching triples already precludes complete loss of parity information. Matching six coordinates at a time narrows uncertainty in ideal accuracy to less than 0.23 percentage points.

| Order r | Minimum accuracy | Maximum accuracy |
|---|---:|---:|
| 1 | 50% | 100% |
| 2 | 50% | 76.32% |
| 3 | 59.6544% | 75.9232% |
| 4 | 59.817088% | 64.737408% |
| 5 | 63.51748608% | 64.6882048% |
| 6 | 63.5291932672% | 63.7574040576% |
| 64 | ≈63.722677% | ≈63.722677% |

For every j ≤ r, counting flipped j-subsets gives E[binom(K,j)] = binom(64,j)/100ʲ. Conversely, a count law satisfying these moments followed by a uniform K-subset gives the required marginals. The all-flip probabilities follow by symmetry and every mixed pattern follows by inclusion-exclusion.

For each r solve these moment equations on two candidate supports, {0,…,r} and {0,…,r−1,64}. On each support interpolate k mod 2 in the binomial basis through degree r. Check the sign of its difference from parity at **every** integer from 0 to 64. A majorant bounds the odd probability above for any admissible law, and a minorant bounds it below. Each candidate has nonnegative mass and attains its corresponding bound by equality on its support. Mixing fills the interval before applying max(q,1−q). At order 64 both supports coincide. The [tests](test_square_parity_error.py) recheck the moments, nesting and independent endpoint with rational arithmetic. The support choices are certified for this parameter set only. These bounds assume exact population marginals, without sampling uncertainty.

[Lean verifies the common optimality argument](SquareParityDual.lean) for arbitrary finite features. Here the feature at index j is binom(k,j), the target is oddness for an upper bound or negative oddness for a lower bound, and the candidate distribution is q in the theorem. The exact Python checker verifies feasibility, moments, pointwise domination after choosing the sign, and equality wherever the candidate has mass. Python and Lean check all 128 numerical certificates. The two order-three certificates also have a separate direct check below.

### Direct kernel check for triples

[Lean](SquareParityTriple.lean) checks the two integer certificates with kernel reduction. Write B = K(K−1), C = B(K−2), and Y = K mod 2. For all 65 counts the checked bounds are

    63K + C ≤ 63Y + 63B
    3Y + 3B ≤ 3K + 2C.

The two witnesses each have total mass one and expected (K,B,C) = (0.64, 0.4032, 0.249984). Taking expectations bounds the odd probability between 0.240768 and 0.403456. Lean checks both endpoint equalities and the corresponding odd masses in millionths. Since both are below one half, subtracting from one reverses the endpoints and gives the stated accuracy interval. The expectation step and the conversion from count laws to uniform subsets remain written here.

### Kernel replay for all 64 orders

Run `heavy-slot -- sh models/check_square_parity_kernel.sh` from the repository root. The [generator](square_parity_kernel.py) emits two concrete theorems per order into a temporary Lean file. The [checker](SquareParityKernel.lean) uses natural-number arithmetic, clearing denominators and splitting each signed coefficient into positive and negative parts. It checks positive scales, support within 0…64, degree, every scaled moment including total mass, odd mass, contact on positive weights and the signed inequality at all 65 counts. Four negative controls exercise incorrect odd mass, polynomial, inequality direction and moment data.

The [replay](check_square_parity_kernel.sh) requires all 128 named theorems to pass kernel reduction with no axioms. This verifies the supplied integer data against the executable predicate. The [moment bridge](SquareParityMoments.lean) proves that the integer recurrence equals Nat.choose for all natural indices, expands the accumulator as a weighted sum, and derives the real normalized moments binom(64,j)/100ʲ for every j ≤ r from checker acceptance. This includes total mass at j = 0. The [soundness and attainment proofs](SquareParitySound.lean) finish the count-law argument directly using linear expectations. The checker does not certify the statistical assumptions of any physical experiment.

### What an accepted certificate establishes

For every input accepted by the checker, `sound` proves that any real linear expectation monotone on counts 0 through 64 with the requested binomial moments satisfies the indicated upper or lower bound on odd probability. The proof translates both signed accumulators, transfers the polynomial expectation by matching moments, then uses equality on the candidate support. Conversely, `attainable` builds such an expectation from the normalized certificate weights and proves it reaches the reported odd mass. The result applies to both certificate directions without relying on how the generator found the weights.

These theorems use Mathlib and standard Lean axioms. The separate integer checks are axiom-free. The forward moment reduction is checked below. The converse uniform-subset realization is checked in the final section. The classification step is checked below for a general permutation channel.

### From noise to classification accuracy

[Lean](SquareParityDecision.lean) treats a uniform word and an independent error drawn from a finite probability law. Each fixed error permutes the input words and either preserves or reverses the target label for every input. For XOR noise the permutation is its own inverse and an odd error count reverses parity. The [XOR specialization](SquareParityXor.lean) checks both the permutation and label change for every finite set of positions.

A decoder may reverse the received label with any probability d(y) depending on the entire received word y. Uniform averaging over inputs is unchanged by each permutation. Thus only the mean a of d matters, and expected accuracy is qa + (1−q)(1−a), where q is the probability the error reverses the label. Lean proves the reduction and shows a constant decision attains the upper bound max(q,1−q). Here constant means always keep or always reverse the received label. If inputs concentrate on a subset, the conclusion can fail. For example, with only even inputs, predicting even is perfect regardless of q.

### From sensor groups to count moments

In [the finite-set model](SquareParityXor.lean), a word is its set of one positions. Toggling a fixed error set is symmetric difference. The theorem `xor_optimal` compares input and output parity directly and proves the optimal accuracy formula for a uniform input independent of the error. The error positions may be dependent.

The theorem `count_moment` counts pairs of an error set and a j-subset of that set, weighted by the probability of the error. Counting by error set gives E[binom(K,j)]. Counting by j-subset gives binom(N,j)/100ʲ when each specified group of j sensors flips together with probability 1/100ʲ. No assumption about larger groups enters this identity.

### Realizing count laws on sensor arrays

[Lean checks the converse](SquareParityLift.lean) for a finite set of N sensors. Given a nonnegative count distribution w on 0 through N, assign each error set e of size k probability w(k)/binom(N,k). Grouping sets by size proves normalization and preserves the expectation of every function of k, including the odd-count indicator.

For a specified group of j positions the number of containing k-subsets is binom(N−j,k−j) when k ≥ j and zero otherwise. The theorem `marginal` uses this count to derive the all-flip probability from the jth binomial moment. The theorem `mixed` removes one required non-flip at a time by subtraction. For disjoint A and B with |A|+|B| ≤ r it yields exactly (1/100)^|A| (99/100)^|B| for flips on A and no flips on B, assuming the prescribed moments through r. This construction requires no independence of larger groups.

### From accepted certificates to complete sensor arrays

[The integration proof](SquareParityArray.lean) connects these interfaces for 64 sensors. The theorem `represent` recovers a count distribution from the certified expectation by evaluating indicators of individual counts. This handles repeated counts in the certificate. The theorem `realize` constructs a normalized nonnegative error law satisfying every required mixed pattern and the exact certified odd mass. Conversely, `universal` proves the signed odd-mass bound for every nonnegative error law with the specified all-flip marginals, even if it lacks permutation symmetry.

The theorem `decoder` realizes the optimal accuracy max(q,1−q) for each certified odd-mass endpoint q, with the uniform input and independent error word assumed by the XOR model. Odd-mass endpoints need not give both extremes of accuracy. If the interval crosses 1/2, minimum accuracy is reached by mixing to q = 1/2. The [mixture proof](SquareParityMix.lean) handles this case and the full interval.

### Exact range of optimal decoder scores

Let L and U be the odd-error probabilities in accepted lower and upper certificates of the same order. The theorem `sharp` in [SquareParityMix](SquareParityMix.lean) proves an equivalence. A value z is the best achievable randomized decoder score for some qualifying sensor law precisely when

    max(1/2, L, 1−U) ≤ z ≤ max(U, 1−L).

The construction mixes entire error laws before sampling a word. Every prescribed local pattern retains its probability, while odd probability interpolates linearly. The decoder is optimized after this mixture, without access to the mixture component. Mixing the two endpoint accuracies directly would miss the minimum when L < 1/2 < U. For this reason the proof interpolates odd probabilities first.

### End-to-end replay

Run `heavy-slot -- sh models/check_square_parity_kernel.sh --intervals` from the repository root. This requires built Mathlib dependencies for the pinned Lean toolchain. Set `PARITY_PACKAGES` to the corresponding Lake packages directory if it differs from the default sibling checkout at `../lean-law/.lake/packages`.

The script rebuilds the eight local proof modules in a temporary directory. It checks the 128 integer certificates without axioms and then [generates 64 theorems](square_parity_intervals.py), one per order. Each states that for every real z, a sensor law with optimal randomized decoder accuracy z exists exactly when z lies between the proposed rational endpoints. Lean applies `sharp` to the two certificates and normalizes the arithmetic. The audit requires all 64 theorem names with the standard dependencies `propext`, `Classical.choice` and `Quot.sound`. This verifies the exact fractions, independently of rounding in the displayed table.

### Even the complete error distribution can miss input dependence

Keep the literal XOR readout Y = X ⊕ E. Draw 64 independent error bits at 1% each. Write R for the parity of errors 2 through 64 and r = (1−0.98⁶³)/2 for its probability of being odd. Draw input bits 2 through 64 independently and uniformly, independent of everything else. Set X₁ to one whenever R is odd. Otherwise draw X₁ with probability (1/2−r)/(1−r) of one. This specifies a joint law, equivalently a channel conditioned on uniform inputs.

X is uniform. So is Y, because E₁ is independent of X₁ and the remaining received bits are masked by independent fair bits. The full error law is unchanged. Yet reversing received parity whenever Y₁ is one succeeds exactly when X₁ = R, since E₁ cancels. Accuracy is 1/2+r ≈ 85.9973%, above the 63.7227% independent-input ceiling. This is a [rationally checked counterexample](test_square_parity_coupling.py) to applying the theorem without its input-independence premise.

A diagnostic needs paired input and output records. Compare the frequency of odd R conditional on X₁ being zero versus one. The two rates here are zero and 2r, whereas the independent model predicts r in both groups. This contrast targets the constructed dependence and cannot certify independence in general.

[Three Lean kernel checks](SquareParityCoupling.lean) verify the reduced eight-cell tables on (E₁, R, X₁). With common denominator 400 × 100⁶³ they check normalization, first input and output balance, equal joint (E₁,R) laws, both success rates, optimality among the four deterministic first-output-bit reversal rules and the diagnostic event. That event has probability (1−0.98⁶³)/4 in the independent case and zero in the coupled case. Extending these tables to all 64 positions uses the independent masking argument above.

### Does the rest of the received word help?

[Lean checks the masking step](SquareParityMask.lean). Fix a tail error pattern for each cell (first error, tail error parity, first input). For the physical XOR interpretation choose each pattern with its stated parity. An independent uniform 63-bit input tail is permuted by XOR with that pattern. Summing over input tails therefore gives the same score as summing over received tails. For each received tail, the decoder reduces to one of the four first-bit rules already checked. The best rule attains the bound while ignoring the tail **when deciding whether to reverse the received parity**. Computing the received parity itself still uses the whole word.

The proof holds for every fixed assignment. Averaging over assignments drawn from the conditional tail-error laws therefore preserves the result, as does averaging over independently randomized decoders. The [averaging proof](SquareParityAverage.lean) checks the finite mixture and the following derivation of the reduced table.

The theorem `collapse` reduces any parity-dependent payoff from sequential 99-to-1 keep/flip draws to two integer counts. At 63 draws, twice the even and odd counts are 100⁶³ + 98⁶³ and 100⁶³ − 98⁶³ respectively. The theorem `generate` checks every table weight against those counts, the first error and the conditional first-input probabilities by clearing denominators. The theorem `average` bounds weighted success over any finite seed distribution selected independently of the table cell and uniform input tail. Each seed can select a different decision rule and a complete assignment of tail patterns to cells. The full joint noise process is represented by these conditional assignments, with the interpretation that each assigned tail has the specified parity. A decoder given additional information about the realized cell would require a different model.

### Can an adaptive observer wait longer?

Consider open paths with an exactly known initial oriented vector. The
task is to orient every noisy line sample, allowing inference from the
whole record. Angular error e is below 1/4 in **half-turns**. Take a
known speed bound and measure elapsed time in units of allowed angular
travel. Paths may slow, stop or reverse. This differs from recovering
the true angle or just the return sign of a closed loop.

For a gap of travel D after cumulative travel P, ambiguity can first
occur there exactly when both inequalities hold,

    P + D ≥ 1/2 − e       and       D ≥ 1/2 − 2e.

Indeed, two paths with the same oriented reading before the gap are at
most 2e apart, and at most 2P apart by the anchor. Opposite choices at
the next reading require separation at least 1−2e. Separation increases
by at most 2D. Conversely, on one great circle move symmetrically from
zero to ±min(P,e), showing the starting line throughout. Over this gap
reach ±(1/2−e) and show the perpendicular line. Both motions fit. Hold
still forever after, so even future readings cannot break the tie.
[Lean](ObserverGap.lean) checks the separation inequalities and witness
magnitudes. The geometric realization is the argument above.

For n positive gaps including the final reading the sharp safe travel
budget is **strictly less than e + n(1/2−2e)**. [Lean](ObserverGap.lean)
checks necessity by induction. For sufficiency scale the widths
(1/2−e, 1/2−2e, …) proportionally to the requested total. Orient the
first reading toward the anchor and each subsequent reading toward its
oriented predecessor. For a general safe schedule use the anchor whenever
P+D < 1/2−e, otherwise use the preceding reading.

Deterministic adaptive timing cannot improve this worst-case count.
Run the schedule on an unchanging starting line. If the budget is reached,
some gap satisfies both inequalities. The symmetric paths above generate
exactly that history until the observer has committed to that gap.
All subsequent observations can agree as well. This assumes a single
forward pass, no retrospective sampling or other sensing actions.

[Exact scheduler](observer_gap.py) · [Boundary and grid tests](test_observer_gap.py).

### Constant velocity changes the observation budget

On a known circle let x(t) = vt in half-turns with |v| ≤ 1 and a known
origin. At each positive sample time we see (vt+a) modulo one with
independent choices of adversarial error |a| ≤ e, where 0 < e < 1/4.
Require the lifted noisy reading vt+a immediately at every sample,
including time T. Write c = 1/2−e and R = c/e. The exact worst-case
criterion for n ≥ 1 readings, with freely chosen times, is

    T < c R^(n−1).

For t < c lift toward zero. Given the previous lifted value z at s,
predict zt/s. Its discrepancy from the next noisy lift is at most
e(1+t/s), strictly below 1/2 when t < Rs. Thus the closest lift is
unique. To schedule backwards with the minimal n, choose the preceding
time strictly between T/R and the preceding cap c R^(n−2), then repeat.
Minimality ensures that cap is at most T. After taking the midpoint the
preceding time also has the minimal count for its stage.

For necessity follow the all-zero transcript of any deterministic online
policy. At the first t with t ≥ c and t ≥ Rs (s = 0 for the first read),
the velocities ±c/t can both have produced every earlier zero by noise
cancellation. At t choose errors ±e with matching signs. The true noisy
lifts are ±1/2 and give the same wrapped observation. This tie also
obstructs orientation. The [Lean proof](ObserverVelocity.lean) verifies
the prediction inequality, opposing velocities and geometric upper
bound from the safe-step recursion. The policy argument is on paper.

At e = 1/8 and T = 100, the [scheduler](observer_gap.py) uses **7**
readings compared with **400** for general speed-bounded open paths.
The [tests](test_observer_gap.py) exercise both signs of the noise at
each step, including exact cap ties. Correct lifting still leaves error
e in the angle. The improvement requires an independently justified
constant velocity and an accurate clock. Adaptive timing alone cannot
establish the motion model.

If only the final noisy lift is required, the immediate-decision lower
bound need not apply. A weaker counting argument still requires logarithmic
growth. Round every true phase to the nearest multiple of 1/M, where
M = ceiling(1/(2e)). This admissible adversary leaves at most M possible
replies per query. At fixed T the velocities j/T for integers |j| ≤ T
all have different exact final lifts under rounding. A deterministic
policy of depth n must therefore satisfy M^n ≥ 2 floor(T)+1. This counts
the full lift in half-turns, not just its orientation modulo two.

### What survives a small velocity variation?

Keep the online noisy lift task. Allow piecewise constant velocities in
[−1,1] whose largest and smallest values differ by at most d. Only this
span bound is known. It bounds neither acceleration nor the number of
changes. Write L = 1/2−2e. At previous time s ≥ e, a uniformly safe next
gap h satisfies

    h min(1, d + e/s) < L.

For s < e use the origin bound s+h < 1/2−e. These are worst-case rules,
sharp on the all-zero history. Particular histories can permit more.

If d+e/s ≥ 1, predict with the previous lifted reading. The discrepancy
is at most h+2e. Otherwise scale that reading by (s+h)/s. With past and
next mean velocities v,w and errors a,b the prediction residual is
(w−v)h + b − a(1+h/s). It is bounded by 2e + h(d+e/s) for every
previous reading. [Lean](ObserverDrift.lean) checks both inequalities.

For the converse take u = e/s and v = min(1,u+d). Move at u until s,
then at v. At or beyond the cutoff, scale both speeds down by the same
factor to reach 1/2−e at s+h. [Lean](ObserverDrift.lean) verifies this
scaling. Earlier readings can all be zero. The path and its reflection
can give opposite noisy lifts ±1/2 at the next tick. For s < e use
constant speeds ±(1/2−e)/(s+h) at the first violation.

The strict next-time cap is continuous and nondecreasing in s. Thus on
the all-zero history iterating the cap gives an upper bound on reachable
time, approached by taking successively smaller positive slack. On a
clock grid, always taking the last tick below the cap is optimal by the
same monotonicity. The [scheduler](observer_gap.py) also rounds cap
iterations upward to certify lower bounds for continuous clocks.

For any fixed d > 0 the increments of the continuous cap iteration
converge to L/min(1,d). Their averages have the same limit, so the
optimal sample count divided by horizon tends to min(1,d)/L. Even a
small fixed span eventually requires linear growth. This worst-case
claim does not say every drifting carrier is difficult to follow.

At horizon 100 and e = 1/8, [tests](test_observer_gap.py) match continuous
lower bounds to schedules on a grid of 10⁻⁹ time units.

| Allowed velocity span | 0 | 0.001 | 0.01 | 0.05 | 0.1 | 0.5 | 1 |
|---|---|---|---|---|---|---|---|
| Minimum readings | 7 | 7 | 10 | 25 | 45 | 204 | 400 |

### When oscillations cancel over time

Keep unit speed bound, exact origin and immediate lifting of each noisy
reading. Replace the velocity span assumption by a uniform phase bound

    |x(t) − vt| ≤ A for some fixed unknown |v| ≤ 1.

Use half-turns and 0 < e < 1/4. Set c = 1/2−e, L = 1/2−2e, E = A+e.
Given a previous observation at s (zero for the anchor), the next time
t > s must obey the following strict inequality for a uniform guarantee
on the all-zero history. It also suffices for every history.

    t < max(c, s+L, (c−A)s/E).

The three terms correspond to predicting from zero, keeping the previous
lift, or scaling that lift by t/s. The last method treats the deviation
from vt and the sensor error together as noise bounded by E. It can
only help for s > 0 and E < 1/4.

For necessity, at or beyond the cap set y = min(e,cs/t). Interpolate
linearly through (0,0), (s,y), (t,c), ignoring the duplicate origin if
s = 0. The speed stays within one. Relative to v = (c+y)/(s+t), the
deviations at s and t are equal and opposite and at most A in magnitude.
They stay bounded between vertices by linearity. Continue at v. Both
this motion and its reflection can produce zero at all earlier samples
and opposite noisy lifts ±1/2 at t. [Lean](ObserverEnvelope.lean) proves
existence of admissible vertices and reference speed, and redundancy of
the scaled term at E ≥ 1/4. The interpolation and policy arguments are
on paper.

The cap is nondecreasing. As with the velocity span, iteration gives
the supremum of attainable horizons. Below E = 1/4, multiplication by
(c−A)/E > 1 eventually dominates, giving logarithmic sample growth.
At and above it, the count equals the arbitrary-motion linear budget.
At T = 100 and e = 1/8 the [exact scheduler](observer_gap.py) gives
7, 9, 12, 22 and 400 readings for A = 0, 1/32, 1/16, 3/32 and 1/8.
These are finite-horizon counts. The change in growth rate is asymptotic.

**An infinite oscillator example.** For |v| ≤ 7/8 take

    x(t) = vt + (1/16) ∑_{j≥1} 2^(−j) sin(√j t).

The geometric sum bounds A by 1/16. Each sine is √j-Lipschitz and
∑ j 2^(−j) = 2, so the perturbation has Lipschitz constant at most 1/8.
Thus 12 samples suffice in the example above. This upper bound uses
no knowledge of individual frequencies. The impossibility construction
ranges over the larger envelope class and need not apply to this specific
series. No claim about physical mode selection follows.

### A common record despite infinitely many sign changes

[ObserverSeries.lean](ObserverSeries.lean) proves convergence, the exact
origin, the 1/16 phase envelope and the unit speed bound above. For every
time t and integer N ≥ 0 it bounds the phase omitted after the first N
modes by 2^(−N)/16. This is uniform in time.

Keep the first N terms and negate all later sine contributions. The same
absolute majorants still apply. The two full signals lie on opposite
sides of the partial sum whenever their tails are nonzero. They genuinely
differ. Take t = π/(2√(N+1)). The first omitted sine is one, the next is
positive because √((N+2)/(N+1)) < 2, and all terms after those two
together have at most half the weight of the first omitted term.
This distinctness argument is on paper.

At error budget 2^(−N)/16 or greater, the partial sum itself is a
permitted reading in both worlds before wrapping. Lean proves this
simultaneously for every t. Thus even a continuously available record
can be identical with bounded adversarial errors. The two error
functions may differ and depend on the signal. This is an existence
result, not a claim about independent sensor noise. Negating the
contributions changes phases by π while preserving frequencies.

For N = 10, error 1/16384 half-turn suffices. Despite this ambiguity,
the observer can still orient the common noisy readings under the
sparse schedule above. Certifying the orientation of a record and
recovering the phases of its constituent modes are different tasks.

In fact the same record admits **uncountably many distinct signals**.
Assign signs independently beyond N. For two assignments let j be
their first differing index (starting at one). Evaluate at π/(2√j).
The differing term has magnitude 2·2^(−j)/16 in the difference.
The sum of the absolute upper bounds for all later differences equals
that magnitude, but the very next bound is strict because its argument
lies strictly between π/2 and π. Hence cancellation is impossible.
All sign assignments share the same uniform tail estimate. This
extension to arbitrary sign sequences is a written argument.

### A noiseless record with a Cantor set of signals

Measurement error is unnecessary if the detector reports only sign and
zero. For a binary sequence b with digits dₙ = ±1, define

    H_b(t) = ∑_{n≥0} 4^(−n) dₙ sin(2ⁿ t)
    S_b(t) = sin(t) (2 + H_b(t)).

[Lean](ObserverNoiseless.lean) proves absolute convergence via a geometric
majorant, |H_b| ≤ 4/3, and identical signs and zeros for S_b and sin(t)
at every real time. Thus all zero crossings and all silence intervals
of a positive-only detector agree, even with a perfect clock. Yet the
map from codes to waveforms is injective.

**Recovering a bit.** Take tₙ = π/2^(n+1). All higher harmonics vanish
and harmonic n reaches its positive peak. For codes b,c agreeing before
n, Lean verifies the exact contrast

    S_b(tₙ) − S_c(tₙ) = sin(tₙ) 4^(−n) (dₙ(b) − dₙ(c)).

A detector with an adjustable threshold can compare the signal with the
midpoint of the two predictions from the recovered prefix. This yields
one bit per query with ideal precision. Use tₙ + 2πn for forward-only
sampling since every harmonic repeats after 2π. No action on the hidden
system is necessary. The original zero threshold has no information
about the code at any time. Changing the measured quantity matters here.

**Topology.** Lean bounds uniform distance by (8/3)4^(−n) for codes
sharing n digits. This proves continuity in the product topology. The
contrast separates any two codes at their first differing digit. For
each finite prefix length the minimum separation over those finitely
many possible first differences is positive. Thus the inverse on the
image is continuous too. The set of signals producing one sign record
contains a homeomorphic copy of Cantor space, uncountable and totally
disconnected. This last topological deduction is on paper. The modes
are harmonics of one frequency, so the example does not require
infinitely many independent frequencies or chaotic dynamics.

**Precision matters.** At the displayed times the margin from the
midpoint is sin(tₙ)4^(−n). For n ≥ 1 use π/2 + tₙ instead. Every
higher term still vanishes and the target has known sign and unit
magnitude before weighting. The carrier is now at least √2/2.
Consequently the required additive accuracy scales as 4^(−n).
Two codes differing only at n have uniform distance at most 2·4^(−n),
so bounded adversarial amplitude errors of 4^(−n) can already hide
that bit for all times. The alternate timing and error comparison are
written arguments assuming exact timing and known prefix.

### One noiseless sign record contains a Hilbert cube

Replace each binary digit above by any real coefficient in [−1,1].
The same geometric majorant keeps the multiplier strictly positive.
[ObserverCube.lean](ObserverCube.lean) proves that the coefficient
space [−1,1]ᴺ (countably infinite product) embeds as a closed subset of
the real waveforms with the topology of pointwise convergence. Every
waveform is continuous and has exactly the carrier's signs and zeros.
Even the sequence of amplitudes at tₙ = π/2^(n+1) is a closed embedding
into the space of real sequences with its product topology.

This strengthens the binary example. The Hilbert cube contains continuous
families of every finite dimension. All of them give the same sign record.
The amplitudes vary across systems. Their time evolution still uses a
single periodic clock, so this result concerns the dimension of the set
of possible signals, not the dimension of an individual orbit.

**Exactly what a finite prefix leaves out.** The Lean theorem
`finitePrefix` proves both directions. The first N sampled amplitudes
agree exactly when the first N coefficients agree. The remaining
coefficients are completely free. Each feasible finite prefix therefore
still allows a whole Hilbert cube of continuations. All countably many
exact readings together determine one waveform. The inverse is continuous
in product topology, which makes no uniform accuracy promise over all
coordinates.

For arbitrary finite point samples a different argument gives a similar
obstruction. Run a deterministic adaptive sampler on the all-zero
coefficient vector. Its m selected times impose m homogeneous linear
constraints on perturbations of the coefficients. In each disjoint
block of m+1 coordinates choose a nonzero kernel vector, rescaled to
maximum absolute entry one. Multiply each block by an independent scalar
in [−1,1]. Absolute convergence permits summing the blocks. All the
resulting signals agree at the selected times, so the sampler follows
the same branch through its stopping decision. A nonzero coordinate in
each block recovers its scalar continuously. This embeds a Hilbert cube
in the ambiguity set for that transcript. This last argument is on paper
and assumes exact point evaluations without additional channels.

### A dense reversible orbit behind a periodic sign record

[ObserverOrbit.lean](ObserverOrbit.lean) moves from a family of periodic
signals to a single dynamical system. The state is a two-sided sequence
of real amplitudes xᵢ in [−1,1], indexed by integers. One tick shifts
every coordinate left, (Fx)ᵢ = xᵢ₊₁. This is a homeomorphism with
continuous inverse. At tick n the detector reads

    Yₙ = (−1)ⁿ (2 + (Fⁿx)₀).

Every state produces the same alternating signs. The alternation is a
prescribed clock factor. The magnitude at each tick depends directly on
the hidden system. It recovers xₙ exactly.

**One orbit can explore the entire state space.** Lean constructs a
nonnegative half of the sequence with this property. Choose a countable
dense sequence of targets. For k encoding a target index j and a
repetition index n, place the target's coordinates −k through k around
position k²+k. The blocks fill [k²,(k+1)²) without overlap. For fixed j
their radii tend to infinity with n. Shifting to those centers approaches
the jth target in product topology. Thus the orbit closure is the full
two-sided cube, although the orbit itself is countable.

**Even the full future amplitudes leave a Hilbert cube undetermined.**
Keep that nonnegative half fixed and choose every negative coordinate
freely. Lean verifies a closed embedding of this cube of pasts, identical
future readings for every choice, and density of every resulting forward
orbit. Information survives in the state. The initial coordinate −1
is at −1−n after n ticks and never passes the sensor. Observations at
all integer times, including the past, would recover the entire state.

The two losses have different causes. The sign detector discards amplitude.
The exact one-sided amplitude detector misses an entire direction of
transport. Neither dense motion nor reversibility by itself ensures that
an observer can reconstruct the state. This discrete model assumes the
shift and clock. It does not derive an arrow of time or a physical clock.

### Removing the prescribed clock

Can the alternating sign above come from a continuous real sensor f of
the current shift state alone? [ObserverClock.lean](ObserverClock.lean)
gives a negative answer for every dense forward trajectory of this
two-sided full shift. If the positive/nonpositive test repeats with any
positive integer period, then f(a)f(b) ≥ 0 for every pair of states.
In particular the sensor cannot report both strictly positive and
strictly negative values. This statement permits zeros.

More generally, suppose f along the trajectory stays within ε of a
periodic real sequence at every tick. The **entire range** of f then
has diameter at most 2ε. A constant at the midpoint of the range
achieves that same tolerance. Thus a periodic fit cannot improve the
best uniform constant fit over the infinite record. This does not
bound average error or a fit over a finite observation window.

The mechanism is stronger than density alone. For any period p, splice
a growing window from state a with one from state b separated by 2np
ticks. As n grows, these spliced states approach a, and their shifted
versions approach b. Continuity and density extend every closed
constraint on pairs of states sampled a multiple of p ticks apart
to every pair of states. Lean verifies this general statement and the
two sensor consequences.

The earlier factor (−1)ⁿ therefore supplied essential structure.
The obstruction is specific to this shift, dense trajectories and
continuous time-independent sensors. It does not exclude an internal
clock carried by an additional dynamical degree of freedom or by
a system with different recurrence properties.

### What a robust two-beat clock requires

[ObserverFactor.lean](ObserverFactor.lean) gives an exact criterion.
Let F be a continuous update on a topological space X with a dense
forward orbit starting at x. A fixed continuous real sensor can alternate
between values ≥ 1 and ≤ −1 along this orbit **if and only if** there
is a subset U, both open and closed, with

    F(y) ∈ U  ⇔  y ∉ U     for all y in X.

The scale 1 just normalizes any uniform positive margin. The two regions
carry a discrete two-state clock. They need not exhaust the internal
structure of either phase. Lean also proves uniqueness up to exchanging
the two labels. Sensors may have different amplitudes, yet they must
agree on the phase partition up to this exchange. Invertibility is
unnecessary for this result.

Why the margin matters: the allowed adjacent pairs of readings form
a closed set. Density therefore extends the constraint to every state.
The gap around zero makes the positive region open and closed. Conversely
the two regions define a continuous ±1 sensor. This establishes when
a two-beat record is readable. It does not explain how a system acquires
that partition or where the update ticks come from.

Apply the result on the **orbit closure**. If it is connected, no such
robust alternation is possible. Connectedness of the ambient space alone
does not suffice: on [−1,1], the reversible map y ↦ −y starting at 1
has closure {−1,1} and alternates perfectly. Conversely, a disconnected
space alone is insufficient. A three-state cyclic permutation has a
dense orbit and cannot flip labels consistently around its odd cycle.
Neither obstruction rules out continuous phase variables or approximate
rhythms over finite windows.

### A clock that appears after an arbitrarily long silence

[ObserverOnset.lean](ObserverOnset.lean) separates visibility from phase
selection. Each real coordinate evolves by x ↦ −2x with inverse x ↦ −x/2.
The observation clips each coordinate to [−1,1] before summing. Clipping
acts only at the sensor. The underlying amplitudes can grow without bound.

For any nonnegative integer k, prepare three coordinates

    2^(−k), 2^(−k), −2·2^(−k).

Before tick k the three visible values cancel. At k they contribute
two equal unit signs and one opposite sign. Their sum from then on
is (−1)ⁿ at tick n. Negating all three reverses the phase. This gives
identical silent prefixes of arbitrary length followed by opposite
persistent clocks. The all-zero state stays silent forever. No finite
silent prefix decides which future follows under these assumptions.

**Infinite populations.** With absolutely summable weights, the observed
sum multiplied by (−1)ⁿ converges to the weighted sum of the original
coordinate signs (zero contributes zero). Lean proves this by dominated
convergence. A nonzero limit eventually gives a positive alternating
margin. A zero limit excludes any such eventual uniform margin.

**Programming the envelope.** Weight the triple for delay k by aₖ.
Lean proves the output at n is exactly (−1)ⁿ times the partial sum of
the weights through n. To produce a desired envelope b, take a₀ = b₀
and aₖ = bₖ − bₖ₋₁ thereafter. Finite total variation makes these weights
absolutely summable, with total absolute coordinate weight three times
the sum of absolute increments including the initial value. The initial
amplitudes, sensor weights and exact cancellation are part of the model.
A delay k uses starting amplitudes on the scale 2^(−k).

This gives a control for claims of spontaneous phase locking. Components
never interact, and the sign reversal is already in the update. The
onset is an effect of the observation rule and the preparation. It does
not explain selection of the period or phase. There is no conflict with
the dense-orbit result: the trajectory here need not be dense in the
ambient space and the alternating margin is only eventual.

### Separating coupling from sensor and probe leakage

[ObserverResonance.lean](ObserverResonance.lean) studies a different
experiment from passive onset. Two complex amplitudes evolve by

    F(x,y) = (a x, b y + c x).

Here a,b are known nonzero multipliers. Unit-modulus multipliers give
rotations. The step is invertible, though it need not conserve energy.
A pulse p adds (p,ℓp) before the step, and the reading is y + m x.
Both probe leakage ℓ and sensor cross-talk m are unknown complex numbers.
Compare a unit pulse and a no-pulse control from the same initial state.
Subtract the control at matching times, first immediately after the
pulse, then after one step. These complex differences satisfy

    d₀ = ℓ + m
    d₁ = c + a m + b ℓ
    z = d₁ − a d₀ = c + (b−a)ℓ.

**Matched multipliers.** When a = b, z is exactly c. The magnitude of
the bias off resonance is |b−a| |ℓ|. This requires matched initial states,
phase-sensitive measurements and stable linear coefficients during the
experiment. Equality of frequencies alone does not equate damped
multipliers with different magnitudes.

**Why more adaptive probes alone can fail.** Change coordinates to
y′ = y + k x. The same records result with

    c′ = c + (a−b)k,   ℓ′ = ℓ + k,   m′ = m − k.

Lean proves the correspondence for evolution, pulses, readings and
finite adaptive feedback policies with the corresponding starting
states. It also proves that equality of the two pulse contrasts implies
this relation. At any one detuned setting choose k = −c/(a−b) to get
c′ = 0. This equivalence assumes unrestricted leakage and no independent
calibration of y. A known bound on leakage can exclude that choice.

**A second setting.** Keep c and ℓ fixed while changing the detuning.
Lean proves the two-setting elimination formula even if m changes.
In particular, exchange the two multipliers while keeping the source
and receiver roles fixed. The mean of the two z values is exactly c.
If ℓ changes from ℓ₁ to ℓ₂, the remaining bias is
(b−a)(ℓ₁−ℓ₂)/2. This protocol measures a linear transfer coefficient.
It does not establish phase locking, a common cause or a universal
advantage for resonance outside this model.

### Energy conservation changes the intervention

[ObserverExchange.lean](ObserverExchange.lean) checks a limitation of the
triangular transfer model. If |a| = 1 and the update preserves |x|²+|y|²
for every input, then c = 0. For reciprocal exchange even an identity
and a full swap give identical adaptive records with the sum sensor and
equal pulses on both components. The swap is reversible and preserves
energy. The earlier matched-multiplier formula cannot be applied blindly.

For a general complex matrix with rows (A,B),(C,D), apply inverse phase
z⁻¹ to the receiver before the matrix and z afterward, keeping the pulse
and sensor fixed. The matched one-step contrast is
d(z) = mA + ℓD + zC + z⁻¹ Bmℓ. Lean verifies that
[d(1)−d(−1)−i(d(i)−d(−i))]/4 = C. This requires a calibrated physical
phase control defining the receiver basis and stable leakage across the
four runs. Merely renaming coordinates supplies no intervention.

### Noise before the threshold can expose the hidden cube

This is a model of [threshold stochastic resonance](https://doi.org/10.1371/journal.pcbi.1000348).
Keep the fixed sign detector and repeat measurements at the same phase
of a stable waveform. At π/2 the first coefficient ±1 gives input 1 or
3 regardless of every later coefficient. Both trigger the noiseless
detector. Add independent uniform noise on [−r,r] before thresholding.
For input x > 0 the chance of silence is zero for r ≤ x and otherwise
(r−x)/(2r), by interval length. With equal priors the optimal one-shot
decision calls silence the smaller signal and a positive reading the
larger. [Lean](ObserverDither.lean) verifies the unique maximum of the
resulting accuracy at r = 3, where accuracy is 2/3. Accuracy tends back
to 1/2 for large r. This optimum is specific to the noise family and task.

At r = 3 only the smaller signal can produce silence, with probability
1/3. With N independent draws the only error is missing every silence
on that input, so accuracy is 1−(2/3)^N/2. Ten draws give 99.13%.
Reusing one identical noise draw at the same phase gives just 2/3.
Randomizing the identical noiseless record afterward leaves accuracy
at 1/2. A calibrated threshold at 2 already succeeds perfectly on one
clean sample. The advantage depends on the sensor constraint.

For the full continuous cube choose r = 4. Every amplitude has magnitude
at most 10/3. Hence at each dyadic sample the probability of a positive
response is (4+S)/8. Lean verifies that the sequence of these probabilities
is a closed embedding of the Hilbert cube. This is identification from
exact response laws. Finite trials only estimate them. The probability
model, independence and the decision argument are stated assumptions
and calculations, not a proof of a biological or cognitive mechanism.

### Three coordinated perturbations suffice

Keep inputs 1 and 3 equally likely. The decoder sees threshold bits only.
Choose a noise vector independently of the input, with each component
uniform on [−3,3). Fire at zero or above. Silence is possible only for
input 1, on [−3,−1). Accuracy equals one half plus half the probability
of visiting that interval at least once.

| Joint design for three draws | Optimal accuracy |
|---|---|
| Shared interval | 2/3 |
| Pairwise independent, lower endpoint | 5/6 |
| Fully independent | 23/27 |
| Pairwise independent, upper endpoint | 8/9 |
| One draw per interval in random cyclic order | 1 |

Divide the range into three consecutive intervals of length two. Label
them 0,1,2. Use a uniform starting label and visit consecutive labels
modulo three, adding independent uniform jitter inside each interval.
Each marginal remains uniform. Exactly one probe distinguishes the inputs.
The gain is deliberate coverage. Known clean amplitudes or a freely
adjustable threshold would change the comparison.

For any input-independent joint design with centered uniform marginals
of arbitrary radii, couple both inputs to the same noise vector. Each
tick distinguishes them with probability at most 1/3. On identical
transcripts a decoder can be right on only one input. The union bound
therefore gives accuracy at most min(1, 1/2+n/6). The first n cyclic
probes attain it for n ≤ 3. Three is minimal within this family.

At radius three, pairwise independence forces the number K of informative
draws to satisfy E[K]=1 and E[binom(K,2)]=1/3. These allow the two
different endpoints above. For independent uniform labels i,j take the
third label to be (1−i−j) mod 3 or (−i−j) mod 3 respectively. Independent
within-interval jitter lifts pairwise independence to the real draws.
[Lean](ObserverDitherDesign.lean) checks the informative interval,
marginal bound, finite weighted bound, interval comparisons and moment
inequalities. The coupling argument above reduces the problem to finite
bit transcripts. [Exact tests](test_observer_dither.py) enumerate the
five designs and verify their marginals, pairs and accuracies.

### How much continuous amplitude survives the threshold?

Normalize input to p in [0,1]. For the radius-four detector p = (4+S)/8.
Each bit tests whether a uniform threshold lies below p. Take n ≥ 1,
draw U uniform on [0,1), use thresholds (j+U)/n for j = 0,…,n−1 and
randomly permute them. Each individual threshold is uniform. The joint
design is independent of p. Keep p fixed during the batch.

Write np = k+f with k integral and 0 ≤ f < 1. The positive count K equals
k + 1{U < f}. Two experiments differ only in which records survive.

| Record | Unbiased estimate | Worst mean squared error |
|---|---|---|
| Independent probes, count only | K/n | 1/(4n) |
| Coordinated probes, count only | K/n | 1/(4n²) |
| Coordinated probes and U | (K+U−1/2)/n | 1/(12n²) |

**Bits alone.** The count estimate has risk f(1−f)/n². Its maximum
is optimal among all estimators unbiased on the whole unit interval
using only the bits, even allowing any joint design with uniform
marginals. Average away private estimator randomness conditional on
the bits. Unbiasedness at zero forces the blank transcript estimate
to be zero. At p = 1/(2n) the chance of any positive bit is at most
1/2 by the union bound. [Lean](ObserverGrid.lean) checks the resulting
finite weighted lower bound, the rounding moments and their maximum.
This lower bound uses the full parameter interval. It does not assert
optimality on the narrower set of amplitudes attainable by our waveforms.

**Retain the offset.** The scaled error is (U−f) modulo one, minus 1/2.
It is uniform on [−1/2,1/2) by translation, giving the displayed
risk. Lean checks the interval bounds. [Exact tests](test_observer_dither.py)
integrate the two branches at rational inputs. The estimate can lie
outside [0,1]. Clipping improves squared error but may introduce bias.
Even if all thresholds are revealed, any nonadaptive design independent
of p partitions the unit interval into at most n+1 cells for each draw.
A uniform prior gives conditional integrated squared error at least
the sum of cubed cell lengths divided by 12, hence at least
1/(12(n+1)²) by convexity. This last written bound shows asymptotic
optimality without claiming an exact finite-n optimum.

The offset is extra information about the observer's own perturbation.
The improvement needs no change to the signal. It does require a stable
input, calibrated thresholds and accurate storage of the offset.

### How many bits of perturbation memory matter?

Keep the shifted grid above and store only K and a deterministic
measurable tag g(U) taking at most M values. The tag is selected before
seeing the replies. Among estimators unbiased throughout [0,1], the exact
minimum worst-case mean squared error is

    (1/12 + 1/(6M²)) / n².

Partition U into M equal bins and replace U in the tagged estimate by
the midpoint of its bin. In units of n² times risk, the answer at
fractional part f is (1−1/M²)/12 + s(1−s)/M² where s is the fractional
part of Mf. To see this, first take f at a bin boundary. The error is
uniform on the centered bin midpoints, up to cyclic permutation. Moving
a fraction s into a bin adds s(1−s)/M² to the risk by splitting that
bin. The maximum occurs halfway through a bin. For M = 2 or 4, the
scheme captures respectively 75% or 93.75% of the possible reduction
from the count-only risk to the exact-offset risk.

**Lower bound.** Average out private randomness. Let D(k,u) be n times
the estimate at count k and tag g(u). For each k from 0 through n−1,
unbiasedness says

    ∫₀ᶠ D(k+1,u) du + ∫[f,1] D(k,u) du = k+f.

Here the second integral runs from f to 1. Differentiating almost
everywhere forces D(k,u) = k + a(u) with mean-zero a taking at most M
values. Scaled risk is R(f) = E[a²] + f(1−f) + 2∫₀ᶠ a(u) du. Sorting
a into increasing order cannot increase this at any f. The first
fraction f then contains the smallest available values, minimizing
their integral among all sets of that size.

Averaging R over f gives 1/12 + E[(a(U)−U+1/2)²] by exchanging the
two integrations and completing the square. On each sorted bin of
width w the integrated square is at least w³/12. Within that bin R
is a quadratic with leading coefficient −1. Its midpoint exceeds its
bin average by w²/12. Weight the midpoint risks by their bin widths.
The maximum is therefore at least 1/12 + ∑w³/6 ≥ 1/12 + 1/(6M²).
Zero-width bins can pad the count to M.

[Lean](ObserverMemory.lean) checks the polynomial identities, cubic
bound and finite aggregation. The unbiasedness reduction, integration
and sorting arguments are on paper. [Tests](test_observer_dither.py)
use exact bin lengths for six memory sizes. This compares a fixed
grid and count-only reply storage. It does not charge for generating
the probes or model memory cost in an organism.

### Encoding perturbation memory in the order of replies

The previous bound counts only K and a separate offset tag. Suppose
instead that the observer already retains an ordered response vector.
For the waveform cube, 29 binary probes can carry the count and a
14-level offset tag together without transmitting the offset separately.

Use the shifted grid at one stable input p. Draw U uniformly on [0,1)
and an independent uniform starting index R modulo 29. Set
d = 1 + floor(14U). Put threshold (j+U)/29 at position R+jd modulo
29 for j from 0 through 28. Conditional on U each position has uniform
rank thanks to R. Unconditionally each threshold is uniform on [0,1).
The order is deliberately correlated with U, unlike a uniformly random
permutation independent of U.

**Decode.** Let S be the set of positive positions and k its size. It
is a cyclic run of k positions at stride d. Find the unique h between
1 and 14 with |S ∩ (S+h)| = k−1. It equals d. To see why, multiply
positions by the modular inverse of d, which exists since 29 is prime.
After translation this gives a run of k consecutive positions. For
nonzero shift r in these coordinates, its overlap is

    max(k−r,0) + max(k+r−29,0).

When 2 ≤ k ≤ 27, only ±1 give k−1. Transforming back and restricting
to the half range leaves d. At counts 0, 1, 28 or 29 the stride is
unidentifiable. These counts are excluded by the waveform bound
1/12 ≤ p ≤ 11/12. [Lean](ObserverOrder.lean) checks the overlap
inequalities, half-range uniqueness and count bounds. The modular
reduction is the written argument above. [Tests](test_observer_order.py)
exercise all 10,556 combinations of starting index, stride and interior
count, as well as the excluded counts and input boundaries.

Feed d−1 and k into the [midpoint estimator](observer_order.py).
Its worst squared error relative to the plain grid count is
1/3 + 2/(3·14²) = 33/98. This captures 195/196 of the available
reduction to exact-offset risk. It does not improve on storing the
same tag directly. A raw ordered batch occupies 29 bits while a count
and a separate tag fit in nine. The result concerns what the observer
throws away by discarding order. It assumes controlled probe placement,
a fixed input throughout the batch and no missing or corrupted bits.

### Protecting the offset tag against damaged replies

The clean decoder can silently return a different tag after a single
flip in the unrestricted count class 2 through 27. For greater protection
use radius 10 in place of 4, hence p = (10+S)/20. The amplitude bound
|S| ≤ 10/3 guarantees 9 ≤ K ≤ 20. [Lean](ObserverDamage.lean) checks
the count bound and proves that minimum cross-tag distance eight
guarantees a unique tag whenever 2e+s < 8, for e arbitrary bit flips
and s known erasures. The true clean record must satisfy the stated
count and damage budgets.

[Exact enumeration](observer_order.py) computes the distance for runs
of all lengths from m through 29−m. Translate and multiply indices by
the inverse of the first stride modulo 29. This Hamming isometry puts
the first run at start zero and stride one. The second stride remains
different up to sign. Reverse it if necessary, then enumerate all
starts, strides 2 through 14 and both lengths.

| Minimum clean count of either bit m | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11–14 |
|---|---|---|---|---|---|---|---|---|---|---|
| Minimum cross-tag distance | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 8 | 9 |

The [tests](test_observer_order.py) verify all entries. For m = 9 they
construct ambiguous records at every boundary 2e+s = 8 by splitting
the differing positions of a closest pair between flips and erasures.
Sharpness is for this count class, which can include patterns unavailable
at a particular waveform phase. The decoder returns all consistent
count/tag pairs or requires a unique tag. Even one flip can obscure
the count while leaving the tag unambiguous.

There is a precision cost. Converting an estimate of p back to S
multiplies errors by twice the noise radius. At equal normalized
worst-case risk, radius 10 costs 6.25 times the amplitude mean squared
error of radius 4. This comparison concerns clean data. Recovering a
tag after damage does not certify the clean amplitude estimate.

### Least radius for three flips on the waveform cube

For the fixed 29-probe cyclic design with 14 equal offset bins and
radius r ≥ 3, the smallest radius guaranteeing recovery of the bin
after three flips is **87/13**. This is for the dyadic samples, unknown
offset and start, and worst-case admissible amplitudes and flips.

[Lean](ObserverRadius.lean) sharpens the amplitude bound to [0,3].
The first sample has value 2 plus its first coefficient. Later samples
have carrier at most sin(π/4) and multiplier at most 10/3. At r ≥ 87/13,
p = (r+S)/(2r) implies 14 ≤ K ≤ 21. Use [waveform_batch](observer_order.py)
and decode with `protected_tag(mask, flips=3, margin=8)`. The broader
class 8 through 21 already has cross-tag distance seven. Radius ten
still has the stronger mixed erasure guarantee above.

**Necessity.** For 3 ≤ r < 87/13, the first sample permits every
amplitude in [1,3], so 29p ranges from below 20 to above 21. Choose
29p just above 21 and a sufficiently small positive U in bin zero.
Count 22 is feasible with start zero and stride one. In a second world
choose 29p = 20, U in the last bin, start seven and stride 14. The
count is 20. Both choices can be made away from rounding boundaries.
The two masks differ in six positions. Flipping three of those positions
on each side gives one record. The [tests](test_observer_order.py)
construct both clean inputs and the collision. The count-22 word lies
outside the certified decoder's domain. Applying margin eight below
the threshold could silently exclude the true bin.

Compared with radius ten, the new radius multiplies the clean
amplitude squared-error bound by (87/130)² ≈ 0.448 at the same normalized
risk bound. This is not a guarantee of accurate amplitude after damage.

### The protected record can lose the signal

At radius 87/13 the first dyadic sample has S in [1,3]. Its count is
between 16 and 21. For a fixed probe schedule all such records are
nested prefixes of one rank order. Replacing every prefix by the first
18 ranks costs at most three flips. The offset bin remains recoverable,
yet the entire amplitude interval now produces one identical record for
that schedule. Even revealing the schedule cannot undo this ambiguity.
This is worst-case corruption with access to the schedule and replies,
not independent random bit errors.

**Protect the signal instead.** Restrict the peak to equally interpretable
endpoints 1 and 3. With radius 29/7 the 29-probe shifted grid always
produces counts 18 and 25 respectively. After three flips, decide 3 at
count 22 or above and 1 below it. The two count ranges are disjoint.

This is the largest radius ≥ 3 permitting guaranteed three-flip endpoint
classification for any input-independent joint probe law with centered
uniform marginals of that radius. Couple the two possible inputs using
the same probes. Every comparison differs with probability 1/r, so
expected Hamming distance is 29/r, regardless of dependence. Above 29/7
this is below seven. With positive probability distance is at most six,
and the two three-flip balls intersect even given the probe values.

Thus no single radius in the preceding cyclic design guarantees both
tasks over their respective input classes. The bin guarantee covers
the continuous waveform family. The endpoint guarantee concerns the
binary input only. [Lean](ObserverTarget.lean) checks the count,
damage and radius inequalities. The coupling and nesting arguments
are above. [Tests](test_observer_order.py) exercise all 406 rank orders
and the [binary decoder](observer_order.py).

### Joint protection with 37 probes

The conflict at 29 probes is design-dependent. Use the same rank
placement modulo 37, radius 37/7, and stride 1 + floor(18U). This
time **one record protects both targets** against three arbitrary flips.

* For every dyadic amplitude in [0,3], the clean count rounds
  (37+7S)/2 to one of the adjacent integers, hence lies in [18,29].
  The minimum Hamming distance between distinct tags over those counts
  is seven. [Enumeration](test_observer_order.py) normalizes the first
  run to start zero and stride one, as above, and checks all remaining
  starts, stride classes and lengths.
* When independently promised that S is 1 or 3, clean counts are
  exactly 22 and 29. The received count is at least 26 precisely for
  the higher endpoint. [Lean](ObserverJoint.lean) checks these count
  implications. [The decoder](observer_order.py) requires the endpoint
  promise explicitly. It does not claim exact continuous amplitude recovery.

**Minimality within the prime cyclic family.** Require at least 14
nonempty offset bins, each assigning a distinct unsigned stride, uniform
independent starting position, radius r ≥ 3, and the two guarantees above.
Smaller odd primes with enough strides are only 29 and 31. The endpoint
distance argument requires r ≤ n/7. For either prime the attainable
peak S = 21r/n lies in [1,3] and gives integer count (n+21)/2 for
every offset, as checked in Lean. Hence the silent ranks form a run
of length four or five.

At most one stride class is absent, so at least one pair (1,2) or
(3,6) remains. Align the starts of the silent runs using the free
rotation. After rescaling, their positions are j and 2j for j from zero
through length minus one. The overlap is two or three respectively,
giving distance four in either case. Two flips per side already suffice
to make the tags indistinguishable. This argument covers any assignment
of the bins to the allowed strides. It leaves composite sizes and other
coding schemes open.

### Why timing order matters even at fixed Hamming distance

Composite lengths do not lower the preceding minimum. For cyclic rank
placement the stride must be coprime to the length to visit every slot.
Reversing the stride leaves the same family of runs at a fixed count
because the start is free. [Lean](ObserverSlot.lean) checks that among
lengths 3 through 36 only 29 and 31 have at least 14 invertible stride
classes up to sign. Lengths one and two plainly cannot. The earlier
obstruction excludes both remaining choices. A fixed permutation of
slots preserves all the Hamming distances used in this argument.

A missing reply with **unknown position** changes the problem. At peak
3 take stride 5 with start 24 and stride 16 with start zero. Delete
slot 20 from the first and slot zero from the second. The original
ordered records then coincide despite identifying different bins.
Indices start at zero.

Use physical slot i⁷ modulo 37 for logical slot i. [Lean](ObserverSlot.lean)
checks the inverse i³¹ modulo 37. For complete records undo the permutation
and use the previous decoder. For one deletion, [enumeration](test_observer_order.py)
checks 18 strides × 37 starts × 12 counts × 37 deleted positions.
All 295,704 cases reduce to 124,947 distinct shortened words with no
cross-tag collision. For binary peaks the surviving counts are 21 or
22 versus 28 or 29, so the endpoint also survives. The finite deletion
check is executable Python, not a kernel proof of the enumeration.

[The decoder](observer_order.py) needs the received length separately,
including any leading or trailing zeros, and a known batch boundary.
It covers three flips on a complete record **or** one unknown deletion
without flips. It does not recover the deleted position in general.
The permutation changes neither the probes nor their marginal laws.
It changes which records can be confused when one response is skipped.

### How large a record does the hidden cube need?

Let B(m) be the smallest fixed binary record length sufficient to
reconstruct every waveform S in the continuous harmonic cube to uniform
absolute error ε = 4^(−m), over all times. The decoder may output an
arbitrary waveform. The encoder has access to the coefficients and m is
known. The bounds are

    m(m−1) ≤ B(m) ≤ ceiling(m(m+1) + (m+1) log₂(3(m+1))).

In particular B(m)/m² tends to one. Thus the number of bits grows as
one quarter of the squared base-two logarithm of inverse precision.

**Lower bound.** For each index i from 0 through m−1 choose equally
spaced midpoints of 4^(m−i−1) bins on [−1,1]. Set the tail to zero.
Two different such codes first disagree at some i, by at least
8ε·4^i. [Lean](ObserverEntropy.lean) supplies a time when harmonic i
peaks in magnitude, higher harmonics vanish, and the carrier magnitude
is at least 1/2. The waveform gap is at least 4ε. No single reconstruction
can cover both. Multiplying the choices gives 2^(m(m−1)) records.

**Upper bound.** Keep indices 0 through m inclusive. Use 3(m+1)4^(m−i)
equal bins for coefficient i and reconstruct at midpoints. The weighted
error at each retained index is at most ε/(3(m+1)). The remaining tail
contributes at most 2ε/3 even when comparing arbitrary admissible tails.
Lean checks this uniform error implication by recursion. The product of
the bin counts gives the upper bound. The packing and counting deductions
are on paper.

[The mixed-radix encoder](observer_entropy.py) takes exact rational
inputs and sets the remaining coefficients to zero. [Tests](test_observer_entropy.py)
check every record through m = 2 and the budget and representative
errors through m = 29. At m = 16 the bounds are 240 and 369 bits.
This measures storage after access to amplitudes. All the packed signals
have identical sign records, so sign-only sampling cannot supply the
required bits even given unlimited time.

### When does listening change the next probe?

A fixed positive amplitude x passes through a sign detector twice. Each
probe adds fresh independent uniform noise on [−r,r]. Only the bit is
visible. The observer controls the radius, never the threshold.

For x in {1,3}, radius 3 can simulate every other radius. Given its bit,
randomly report silence with probability u after a firing and v after a
silence. [Lean](ObserverNoiseChoice.lean) proves suitable u,v exist for
every target radius. Repeating this simulation with fresh coins, picking
each target radius from the simulated history, preserves every finite
adaptive transcript law by induction. Feedback buys no advantage here.

For {1,2,3}, Lean proves no single radius can simulate every other radius
by processing one bit. Radius ≤ 2 merges 2 and 3. Above 2 their silence
probabilities differ, so mapping both to zero as radius 2 requires would
force a constant output.

**Strict feedback advantage.** Take prior weights (2,8,7)/17 and score
correct identification. Start at 3, switch to 2 after silence and stay
at 3 after firing. Optimal success is 173/306 versus 5/9 for the best
prearranged pair, a gain of 1/102. These weights were selected by search
to exhibit a gap. Equal priors need not give the same result.

Why a finite search suffices for all radii follows from the silence law.
Between successive breakpoints 1,2,3 the vector of silence probabilities
is affine in 1/r, hence a mixture of the endpoint experiments. Below 1
the bit is constant. Above 3 mix radius 3 with a fair coin. Any input-
independent coin can be generated from the constant bit by randomization.
Preselect all mixture choices and random coins for each node of the
decision tree independently. Averaging cannot beat the best deterministic
tree, and a prearranged schedule stays prearranged by sharing the second
radius choice across branches. [Exact tests](test_observer_noise_choice.py)
enumerate 9 fixed pairs and 27 trees, summing the largest prior-weighted
likelihood at each leaf. The reduction and adaptive induction are on
paper. This concerns active sensing of a stable signal. It does not
establish that an intelligence uses this mechanism.

### A sharp ceiling across priors

Keep the same detector, three amplitudes and two fresh probes. Vary the
prior (a,b,c) over the entire simplex. The largest absolute improvement
in identification accuracy from feedback is **12/1183** (about 1.014
percentage points), attained only at (144,576,463)/1183. Equal priors
give zero. The earlier example attains 1183/1224 of the maximum.

Scale conditional success probabilities by 144. A strategy's payoff
vector gives its three scores for the three true amplitudes. Radius 1
can be dropped since ignoring any bit simulates it. The remaining
radii 2 and 3 have silence probabilities (3,0,0)/12 and (4,2,0)/12.
[Enumeration](observer_prior.py) checks all 8 trees with all 81 leaf
labelings, including the four prearranged schedules. Coordinatewise
dominated points cannot improve a nonnegative prior's expected score.
Only two surviving adaptive vectors are absent from the fixed frontier.

| Adaptive vector | Fixed vectors mixed for a bound | Integer weights |
|---|---|---|
| (12,44,144) | (0,44,144), (16,40,144), (63,144,0) | 439,732,12 |
| (44,24,144) | (16,40,144), (48,20,144), (63,144,0) | 427,2500,12 |

Normalize each row's weights to sum to one. Subtracting its mixture
from the adaptive vector gives the same difference in every coordinate,
1728/1183 or 1728/2939 respectively. The best fixed score is at least
the mixture score. Divide by 144 to obtain the probability bounds.
At the maximizing prior all three fixed vectors in the first row tie
for best. Probe at 3, then at 2 after silence or 3 after firing. Guess
1 for two silences, 2 for one and 3 for none to attain the first vector.

[Lean](ObserverPrior.lean) proves the global bound and uniqueness given
the payoff inequalities. [Exact tests](test_observer_prior.py) check the
finite enumeration premises, attainment and equal priors. They also
search all vertices formed by fixed-score ties and simplex boundaries,
since each adaptive vector's advantage is affine on each fixed-winner
region. The reduction from continuous radii remains a paper argument.

### One switch changes the error exponent

The equal-prior null result ends at three probes. Keep the same stable
source, fresh independent uniform noise and bit-only readout. With n
probes the optimal rule is to use radius 3 until the first silence,
then radius 2 for every remaining probe. Classify by maximum posterior
weight. The rule needs only one bit of memory to choose the next probe,
although the final classifier can use the history.

| Probes | Best fixed count at 3 | Fixed error | Adaptive error |
|---|---|---|---|
| 4 | 4 | 0.399177 | 0.384324 |
| 20 | 12 | 0.067467 | 0.012622 |
| 40 | 24 | 0.007337 | 0.000240 |
| 80 | 48 | 0.00008538 | 0.0000001544 |

**Optimality.** The endpoint mixture argument applies at every node of
a finite tree. Silence at 2 identifies level 1. Silence at 3 eliminates
level 3, after which radius 2 dominates. To simulate radius 3 on levels
1 and 2, report silence with probability 1/6 after firing and 5/6 after
silence at 2. This gives probabilities 1/3 and 1/6 as required.

Let a,b,c be unnormalized weights with c ≥ max(a,b). This condition
persists on all-fire histories. Error mass at zero probes is a+b.
The switch rule's error mass L satisfies

    L(n+1,a,b) = L(n,2a/3,5b/6) + min((a/3)(3/4)^n, b/6).

The second term counts a first silence followed by n firings. Starting
at 2 with optimal continuation costs L(n,3a/4,b) by induction.
[Lean](ObserverHorizon.lean) proves the displayed recurrence's value is
at most that alternative for every n. This proves optimality by backward
induction under the stated condition on c.

**Exponential separation.** Write A and F for adaptive and best fixed
error at equal priors. The all-fire record and Lean's upper bound give

    (5/6)^n ≤ 3A ≤ (5/6)^n + 4(3/4)^n − 3(2/3)^n.

For a fixed schedule with k probes at 3, confusion between levels 2
and 3 gives 3F_schedule ≥ (5/6)^k. For levels 1 and 2, let P,Q be
the two transcript laws. Their overlap satisfies
3F_schedule ≥ Σ min(P,Q).
By Cauchy–Schwarz this overlap is at least (Σ √(PQ))²/2 since
Σ max(P,Q) ≤ 2. Independence factors the squared affinity into

    (3/4)^(n−k) ((√2+√20)/6)^(2k).

Multiplying the two lower bounds gives 18F² ≥ (3/4)^n for the best
schedule, since (5/6)((√2+√20)/6)² > 3/4. Thus F/A diverges at
least exponentially even as both errors vanish. A fixed schedule
splitting probes evenly suffices for vanishing error by checking for
silence at 2 first and then at 3.

[Exact calculations](observer_horizon.py) give the table and first
strict gain 77/5184 at four probes. [Tests](test_observer_horizon.py)
compare with independent decision-tree recursion through nine probes
and check selected bounds through 160. The probability reduction and
fixed-schedule bound are paper arguments. The advantage concerns
feedback under fresh noise. Coordinated draws change the experiment.

### Three memory states suffice

The first-silence policy can also classify without keeping the history.
Count silences, saturating at two. Start at zero.

| State | Next radius | Guess if stopped |
|---|---|---|
| 0 | 3 | 3 |
| 1 | 2 | 2 |
| 2 or more | 2 | 1 |

The same machine is Bayes optimal at **every horizon n ≥ 5** for equal
priors, and eventually for every fixed strictly positive prior. It needs
neither a clock nor the prior at runtime. The stopping horizon here is
fixed independently of the observations. Three states are minimal for
a deterministic readout of this kind at equal priors for n ≥ 5. Two
states can output only two guesses, hence err at least 1/3. The counter
already beats that at five probes and its error decreases thereafter.

For weights a,b,c the unnormalized error is

    R = b(5/6)^n + a[4(3/4)^n − 3(2/3)^n].

Level 3 never goes silent. Level 2 errs only with zero silences. Under
level 1, zero or one silence gives an error. The two probabilities
evolve as (u,v) ↦ (2u/3, u/3 + 3v/4) from (1,0).

**Sufficient conditions.** For n ≥ 1 require 2a(4/5)^(n−1) ≤ b and
R ≤ c. The first condition makes level 2 a best guess for every
one-silence history under the switch rule. With i firings before and
j after the silence, its level-1 to level-2 odds are
(2a/b)(4/5)^i(3/4)^j, where i+j=n−1. At four equal-prior probes a
silence on the final probe gives odds 128/125, so timing still matters.

To compare against unrestricted history-dependent policies, let B
be the optimal error mass. The endpoint reduction and the two-level
simulation after silence give the Bellman recursion in
[Lean](ObserverCounter.lean). Lean proves min(c,L) ≤ B ≤ L using the
preceding section's recurrence L, now interpreted as forcing guess 3
on all-fire histories. A policy guessing otherwise on that history
loses at least c. Lean checks the counter probabilities, L = R under
the first condition and B = R under both. Both conditions eventually
hold since the powers decay. The sensor-to-recursion reduction remains
on paper. [Tests](test_observer_horizon.py) compare with full decision
recursion for 27 priors through ten probes. This is a fixed three-level
source. No general bound on memory for a changing source follows.

### A single detector fault changes the memory requirement

Independently replace each firing by silence with probability p in (0,1).
Keep the source fixed and equally likely. At every level and any
radius, both readings now have probability at least δ = min(p,(1−p)/2).
The zeros in the noiseless channel mattered.

| Probes at p = 0.01 | Three-state accuracy | Radius 3, full count accuracy |
|---|---|---|
| 15 | 89.060% | 78.326% |
| 40 | 79.266% | 91.475% |
| 500 | 33.785% | 99.9994% |

The counter eventually records two silences almost surely under each
level and always guesses 1 thereafter. The fixed-radius observer keeps
the total firing count and uses maximum likelihood. The three firing
rates are (1−p) times 4/6, 5/6 and 1. By the law of large numbers even
nearest-rate decoding succeeds asymptotically, so maximum likelihood
does too. The count takes at most ceil(log₂(n+1)) bits.
[Exact calculations](observer_false_silence.py) use the binomial law
and [tests](test_observer_false_silence.py) check counter probabilities
against forward state updates.

**Why changing the finite controller cannot restore consistency.**
Fix any deterministic finite machine whose state chooses the radius and
whose update depends on state and bit, with no external clock. Its
terminal guess may depend on the horizon. Run two independent copies
at levels 1 and 2. Every pair of bit choices has conditional probability
at least δ². In the common transition graph, choose a path of length d
from the initial state to a root in a terminal strongly connected
component. Both copies can follow it with probability at least δ^(2d).

From that root restrict attention to pairs reachable in equal time.
This finite set is closed under joint updates. For histories u,v of
equal length and respective return paths i,j to the root, the words
i v j and j u i return both copies together. Choose one such pair of
returns for each reachable pair. Pad the shorter durations up to their
maximum L with identical bits after meeting. Thus from any reachable
pair, the chance of matching after exactly L steps is at least δ^(2L).
Apply this to the last L steps. For every n ≥ d+L, equal final states
have probability at least δ^(2(d+L)). When they coincide, at least one
guess is wrong. Equal-prior error is therefore at least δ^(2(d+L))/3.

[Lean](ObserverOverlap.lean) checks the equal-length return construction
and propagation of a uniform path bound through a transition average.
The graph selection, finite maximum, probability interpretation and
error reduction above are paper arguments. The floor depends on the
machine. This argument does not cover a growing state budget or updates
scheduled by an external clock.

### An external clock restores consistency

Keep the same independent false silences with a fixed unknown rate
0 ≤ p < 1. An externally scheduled observer needs only three internal
bits to make its probability of error tend to zero. The external
controller supplies an unbounded schedule independent of the signal
and all responses. A periodic clock would fold into the finite state
and still face the previous obstruction when p > 0.

Compare pairs of radii. Before faults the probabilities of two firings
are as follows.

| Level | (1,9) | (1,4) | (3,3) |
|---|---|---|---|
| 1 | 5/9 | 5/8 | 4/9 |
| 2 | 11/18 | 3/4 | 25/36 |
| 3 | 2/3 | 7/8 | 1 |

Faults multiply all entries by (1−p)². In comparison with (1,9),
the last column wins exactly above level 1. Against (1,4) it wins
exactly above level 2. Each losing probability is at most 25/27
of the winner. A block repeats one pair k times and writes its vote
only if all 2k readings fire. The worse vote's write probability b
is then at most r = (25/27)^k times the better one's probability g.

Store one answer bit for each comparison and one shared flag recording
any missed firing in the current block. Reset the flag on every block
boundary. Guess one plus the sum of the answer bits. At stage k, for
each comparison separately, run k^k cycles of a zero-voting block
followed by a one-voting block. Keep both answers across stages.
[Implementation](observer_schedule.py) separates the schedule generator
from the eight-state transition function. Stage k costs 8k·k^k probes.

If e is the probability a comparison bit is wrong, one cycle leaves
error at most b+(1−b)(1−g)e. Fresh blocks are independent of the
previous answer. [Lean](ObserverSchedule.lean) verifies the table's
ordering, amplification and iteration bound. After m cycles error is
at most r+(1−g)^m(e−r). Here g = G^k for a fixed G > 0. At stage end
the bound is at most r+exp(−(kG)^k), which tends to zero for every
fixed p < 1. Within a stage the cycle bound never exceeds max(e,r)
for starting error e. A partial cycle can add at most b. Thus the
union bound gives vanishing classification error at arbitrary
deterministic observation times, including between stage boundaries.

[Exact tests](test_observer_schedule.py) propagate the state law through
the first three stages at three fault rates for all levels. The
probability interpretation and limit are on paper. This construction
trades growing external timing information and very long experiments
for bounded internal memory. It assumes faults are independent and
common to all settings. It makes no sample efficiency claim.

### Reading the cube one comparison at a time

The leading storage bound survives removal of coefficient access. Let

    S(t) = sin(t) [2 + Σ c_j sin(2^j t)],   |c_j| ≤ 4^(−j).

At precision ε = 4^(−m), an observer can recover a waveform within ε
uniformly using at most

    m(m+1) + (m+1) ceil(log₂(32(m+1)))

yes/no amplitude comparisons. The earlier packing requires at least
m(m−1) even for adaptive comparisons, since a binary tree of depth B
has at most 2^B leaves. At m = 16 this gives 240 to 442 comparisons.
The leading term is m². Fixed zero-threshold histories are identical
for every member of the cube.

**Assumptions.** The input repeats unchanged. The observer asks whether
S(t) ≥ h at specified phases with exact adjustable thresholds. Repeated
queries can use later periods. Only responses are counted. Timing,
threshold precision, computation and working memory are separate costs.

**Phases.** Write u_i = π/2^(i+1), s_i = sin u_i. At π/2 the signal is
2+c₀. For n ≥ 1 sample at π/2+u_n, where the carrier cos u_n ≥ 1/√2.
Set d₁ = −c₁ and d_j = c_j for j ≥ 2. Then

    A_n = S(π/2+u_n)/cos u_n − 2 − c₀ cos u_n
        = Σ_{j=1}^n d_j s_{n−j},       A₀ = 0.

The first harmonic above the carrier acquires a π shift, the others
whole turns. Indices above n vanish at integer multiples of π.
Subtract half the preceding value. The coefficient of d_n is one
and the earlier terms have weights w_i = s_{i+1}−s_i/2 at i=n−j−1.
These are nonnegative with total at most 1/2 over any prefix, by
telescoping (u−sin u)/2. This controls error accumulation.

**Protocol.** Put E = ε/(3(m+1)). Bisect [−1,1] for c₀ to error E/8.
Predict P = Y_{n−1}/2 + Σ_{j<n, j≥1} estimated_d_j w_{n−j−1}, where
Y₀ = 0. Suppose Y_{n−1} is accurate to E/4 and previous d estimates
to E. Then |A_n−P−d_n| ≤ E/8+E/2. Substituting estimated c₀ for c₀
in A_n gives y within E/8 of A_n. Bisect around P with radius
4^(−n)+E for y, converting each trial z into the amplitude threshold
cos u_n (2 + estimated_c₀ cos u_n + z). For each n including zero,

    2(m−n) + ceil(log₂(32(m+1)))

queries suffice for error E/8 by halving the radius. Set Y_n to the
result and estimated_d_n = Y_n−P. This preserves both induction bounds.
Undo the sign, clip to the allowed intervals only for output and set
the tail to zero. The earlier uniform cover applies. Thresholds and
estimates are reproducible from m and the bits.

[Lean](ObserverBinary.lean) checks the weight budget, weighted error
bound and scalar recovery step. The phase expansion, induction and
query count are written arguments. [Decimal simulation](observer_binary.py)
and [tests](test_observer_binary.py) check replay, sample phases and
coefficient errors through m = 64 on selected inputs. Decimal arithmetic
does not certify arbitrary threshold decisions.

### The second term is necessary

For the continuous harmonic cube at uniform tolerance ε = 4^(−m), both
the minimum fixed record length and the minimum worst-case depth of
adaptive amplitude comparisons are

    m² + m log₂ m + O(m).

The earlier binary observer gives the upper bound. The lower bound
allows arbitrary reconstructions and arbitrary binary questions. The
observer's output must be determined by its bits and the known m.

**Cancellation bound.** Fix the first two coefficients and vary only
a finite tail starting at index 2. Write the difference as sin t F(4t)
with F(u) = Σ a_j sin(2^j u), where a_j is the difference of the
scaled coefficients at index j+2. If this difference of signals has
uniform norm at most D, then Σ |a_j| ≤ 8D.

Indeed, at t = u/4 and t+π/2 the same F(u) occurs with factors sin t
and cos t. Thus |F(u)| ≤ 2D. If F ≤ H, compare F(v) and F(v+π).
The first term can contribute |a₀ sin v| while higher terms agree.
Repeat at v+π/2. Averaging the two upper bounds cancels the term at
frequency 2 and keeps all frequencies divisible by 4. The remaining
series evaluated at 4v is bounded above by H−|a₀|/2. Iteration bounds
the even-index absolute sum by 2H. Dropping the first term by averaging
over a π shift gives the same bound for the odd indices. Take H = 2D.
[Lean](ObserverLacunary.lean) checks this inequality for every finite
real coefficient list.

**Volume per record.** For m ≥ 2 use the earlier separated midpoint
grids only at indices 0 and 1. Their 4^(m−1)·4^(m−2) prefix choices
require disjoint records even with different tails, by harmonic
isolation. Set indices j ≥ m to zero. Within each prefix let the
d = m−2 scaled coefficients at j = 2,…,m−1 range over the entire box
of side lengths 2·4^(−j).

Signals sharing a reconstruction are within 2ε of one another. Choosing
one representative per nonempty record, its coefficient set lies inside
an ℓ¹ ball of radius 16ε by the cancellation bound. Its volume is at
most (32ε)^d/d! by partitioning the ball into orthant simplices. Only
the covering balls need be measurable. Divide box volume by ball
volume and multiply by the prefix count to obtain at least

    2^[m(m−1)−2d] · d!

records. Taking logs gives the second term by the factorial estimate
log₂(d!) = d log₂ d + O(d). The volume argument is on paper.
[Integer bounds](observer_binary.py) retain the stronger of this and
the earlier packing. [Tests](test_observer_binary.py) independently
compute the volume ratio through m = 129. At m = 64 the resulting
interval is 4193 to 4940 comparisons, up from a lower bound of 4032.
The coefficient of the remaining linear term is unresolved.

### How precisely must a comparison be set?

The same binary query count works with bounded errors on every probe.
Put ε = 4^(−m) and E = ε/(3(m+1)). Allow phase error E/2048 radians
and total threshold error E/1024 in amplitude, even chosen adversarially
on each query. Errors need no independence or averaging.

The hidden sum is 2-Lipschitz since Σ 2^j 4^(−j) = 2. The full signal
has Lipschitz constant at most 16/3. Thus phase and threshold errors
together move the signed comparison margin by at most E/256. Dividing
by the nominal carrier, always at least 1/2 at our phases, leaves
normalized uncertainty η ≤ E/128.

If a target lies within R+η of the current midpoint, an answer correct
outside the η ambiguity band leaves it within R/2+η of the selected
half's midpoint. The uncertainty does not accumulate. The earlier query
count leaves nominal radius at most 3E/32 at index zero. At positive
index i ≤ m it leaves at most

    E [3(m+1) + 4^(i−m)] / [32(m+1)] ≤ 7E/64.

Even adding η gives less than E/8. Thus the stability induction and
uniform guarantee survive without extra answers. Nominal phases are
exact dyadic turns with at most m+2 fractional bits. Rounding thresholds
to 2m+ceil(log₂(3072(m+1))) fractional bits consumes at most half the
threshold budget. Any arithmetic and calibration errors must fit the
remainder. Nominal angle representation alone does not guarantee the
required physical timing accuracy.

**Obstruction.** For ε < a ≤ 1, consider the pair sin t (2 ± a sin t).
Changing the requested threshold h to h ± a sin² t gives identical
margins in both worlds. All adaptive transcripts can therefore coincide,
yet the values at π/2 differ by 2a. No reconstruction can be within ε
of both. Hence for m ≥ 1 even with perfect timing, the maximum tolerable
adversarial threshold error lies between ε/(3072(m+1)) and ε.
This concerns per-query uncertainty. A known coarse grid alone does
not supply the adversarial shifts.

[Lean](ObserverPrecision.lean) checks the infinite-series speed bound,
comparison margin, bisection invariant and masking example. The radius
calculation and adaptive transcript induction are on paper.
[Grid implementation](observer_binary.py) emits exact dyadic requests
from a Decimal predictor. [Tests](test_observer_binary.py) inject both
signs of the residual margin budget through m = 64. They simulate the
phase error envelope and do not certify predictor arithmetic or hardware.

### Exact threshold boundary with unrestricted finite depth

Hold timing exact, allow arbitrary nominal real thresholds and let the
actual threshold vary independently within ±δ of each request in the
worst case. Fix 0 < ε < 1. A finite-depth deterministic protocol can
guarantee uniform error at most ε on the entire cube **if and only if
δ < ε**. This settles feasibility when query count may increase. The
tolerance at the earlier near-optimal bit budget remains open.

**Lower bound including equality.** Keep only the coefficient a at
index zero, so S_a(t) = 2 sin t + a sin² t, |a| ≤ 1. For δ < 1,
choose any center c in [−1+δ,1−δ]. The nominal answers for c are
simultaneously possible for both c±δ. At each query a threshold shift
of ±δ sin² t restores the nominal margin, including ties. Thus a leaf
reconstructing the value at π/2 must approximate 2+c within ε−δ.

For any phase the nominal answer is monotone in c. Following the answer
at the midpoint of the remaining interval retains at least one closed
half interval at each step. After B questions the width is at least
2(1−δ)/2^B. Consequently

    1−δ ≤ (ε−δ) 2^B.

[Lean](ObserverBoundary.lean) checks this for arbitrary finite adaptive
trees, including the impossibility at δ = ε. Larger uncertainties
include the same adversary. With only the scalar coefficient unknown
this inequality is sharp. Probe at π/2, subtract the known offset 2,
and halve the current excess radius R−δ each time, as justified by
the earlier bisection invariant. Recovering the coefficient to ε also
recovers the whole scalar waveform to ε.

**Full cube construction.** Let s = ε−δ > 0. Use N = ceil(128/(3s))
equally spaced phases per period. At each phase start with radius 10/3
and bisect the excess over δ to at most s/2. This costs

    ceil(log₂(2(10/3−δ)/s))

queries per phase. Reconstruct by the nearest phase, at angular distance
at most π/N. The speed bound and π < 4 give interpolation error at most
s/2. Total error is at most δ+s = ε. This proof allows a piecewise
constant reconstruction. It can be much more expensive than the
harmonic decoder.

[Exact rational protocols](observer_boundary.py) implement both
constructions. [Tests](test_observer_boundary.py) check every answer
path for selected scalar tolerances and a grid with alternating extreme
errors. The grid and scalar upper bounds are written deductions.

### What a short transcript can conceal

Let ε = 4^(−m) and d = m−1. Keep exact timing and per-query adversarial
threshold error bounded by δ. Two different limitations apply.

**The dyadic phases.** For m ≥ 3, even unlimited queries at the
binary observer's phases cannot guarantee uniform error ε if
δ > 4ε/(3d). Together with the precision budget above, this pins the
order of the tolerable error for those phases to Θ(ε/m).

Take coefficients c₀ = c₁ = 0 and c_j = (−1)^j a for 2 ≤ j ≤ m, with
zero tail, choosing 4ε/(3d) < a ≤ min(δ,ε). Compare this perturbation
of 2 sin t with its negative perturbation. At π/2 it vanishes. At
π/2+u_n its nonzero terms in descending index order alternate with
decreasing absolute magnitudes, so the deviation is at most a. This
also holds for n > m. At 2π/3 every term instead contributes 3a/4
because 2^j alternates between 1 and −1 modulo 3. The deviation exceeds
ε there. Shifting each threshold by the signed deviation makes both
records identical to the baseline. [Replay tests](test_observer_discrepancy.py)
exercise the encoder through m = 64 with a = 1.5ε/d.

**Arbitrary phases.** Suppose m ≥ 10 and δ > 0. Every deterministic
adaptive protocol guaranteeing error ε with at most B queries satisfies

    B > exp(d (δ/ε)² / 162) / 2.

Thus a fixed positive fraction of ε as adversarial uncertainty costs
exponentially many probes in m. A polynomial budget requires
δ/ε = O(√(log m / m)). This leaves a gap for better phase designs.

Run the tree on 2 sin t with zero threshold shifts and list the phases
on that one path. Choose d signed coefficients of magnitude a = 9ε/d
at indices 2 through m. All fit since a ≤ ε. Write the perturbation as
sin t F(4t). At the listed phases seek small values by minimizing
the sum of cosh(λ F(4t)) one sign at a time, from high frequency down.
The average over either sign multiplies each summand by at most
exp((λa)²/2). Hence one sign keeps the whole sum within that factor.
After d choices the sum is at most B exp(d(λa)²/2). Since
exp(|x|) ≤ 2 cosh x, every listed deviation is at most δ if

    2 B exp(d(λa)²/2) ≤ exp(λδ).

Set λ = δ/(da²). This condition holds exactly when B is at or below
the claimed cutoff. But the absolute coefficient sum is 9ε, so the
cancellation bound forces some deviation above ε. Both signs of the
whole perturbation can reproduce the baseline path by shifting the
thresholds there. This defeats adaptation because matching each answer
also matches the next question. No claim is made for a randomized
observer against a fixed input with a permitted failure probability.

[Lean](ObserverDiscrepancy.lean) constructs the signs for every finite
phase list under the exponential inequality and proves the simultaneous
small sampled values and large off-sample deviation. Parameter
substitution, the decision-tree reduction and the separate alternating
example are written arguments.

### A second phase grid improves noise tolerance

For m ≥ 2 and ε = 4^(−m), let L = 2^k be the smallest power of two
at least √(m+1). With exact phases, a deterministic observer tolerates
per-query adversarial threshold shifts up to **ε/(512L)** using
m² + O(m log m) comparisons. This improves the dyadic-only tolerance
order from ε/m to ε/√m while preserving the leading query term. It
does not preserve the earlier second-order query bound. The gap to the
polynomial-budget obstruction is now a factor of order √(log m).

**First pass.** Set E = ε/(16L), M = m+2+ceil(k/2). Then 4^(−M) ≤ E,
so the absolute coefficient tail beyond M sums to at most E/3.
Run the earlier dyadic predictor through M with coordinate budget E
and max(6, 2(m−i)+k+9) comparisons for coefficient i. Halving its
initial radius leaves at most E/32 + E/64. The normalized threshold
error is at most 2δ ≤ E/16. Together these are below E/8, as required
by the earlier induction. The resulting coefficients are accurate to E.

**Second pass.** Write d = M−1 ≤ 2L². Choose N the smallest power of
three at least 3d. For r = 0,…,N−1 set u = 2πr/N. Probe t = u/4 if
u ≥ π, otherwise t = u/4+π/2. The carrier is at least 1/√2 and
sin(2^j t) = sin(2^(j−2) u) for j ≥ 2. Predict each amplitude from the
first pass. Its error is at most (M+2)E including the tail. Bisect about
that prediction with this radius for ceil(log₂(M+2)) comparisons. The
final amplitude error is at most E+δ. Divide by the carrier, subtract
2 and the first two estimated terms. Against the true retained high
terms the residual error is at most √2(E+δ)+2E+E/3 ≤ 4E.

**Why the harmonics separate.** The d sine columns B_i(r) with
frequencies 2^i, 0 ≤ i < d, have distinct nonzero residues up to sign
modulo N. Indeed 4^h−1 has exactly 1+v₃(h) factors of three for h ≥ 1.
Cubing a number congruent to 1 modulo 3 adds one factor by the binomial
expansion, and raising to an exponent coprime to 3 preserves the count
by the geometric sum. A collision would give N dividing 4^h−1 for
0 < h < d, impossible since h would be divisible by N/3. Product-to-sum
and the finite geometric series now give Gram matrix (N/2)I.

Project the second-pass residual readings onto each column and multiply
by 2/N to recover coefficients 2 through M. [Lean](ObserverFrame.lean)
proves the dual sign and squared error bound assuming this Gram identity.
For errors bounded by 4E, total absolute projection error is at most
4E√(2d) ≤ 8LE. Add 2E for the first two coefficients and E/3 for the
discarded tail. This is less than ε and bounds the waveform error at
every time. The first pass costs m² + O(m log m) and the second costs
O(m log m) since N < 9d. Grid arithmetic and combining the two passes
are written arguments.

[Decoder](observer_frame.py) uses exact rational phase commands and
Decimal predictions. [Tests](test_observer_frame.py) verify signed
residue separation and radius budgets through m = 512 and reconstruct
an alternating tail with additional high harmonics through m = 64.
Each threshold is moved against the nominal answer. These simulations
do not certify arithmetic rounding or the physical phase clock.

### The polynomial-budget tolerance order

The [phase-list argument](HARMONIC_PHASES.md) closes the preceding
asymptotic gap for deterministic observers with exact timing and
unrestricted design cost. The optimal order of adversarial threshold
tolerance at polynomial query budget is ε√(log m / m). A common list
of test angles and a feasible-prefix decoder achieve this order with
m² + o(m²) answers. Efficient list construction remains open here.
