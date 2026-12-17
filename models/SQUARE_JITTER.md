# When can timing imitate weak alignment?

Use the [two-phase readout](SQUARE_DWELL.md). Cycle i has a phase offset δᵢ shared by both samples, which remain a quarter turn apart. Offsets may be arbitrary but must be fixed independently of the measurement noise. Given the path, all preparations are independent. Only the negative product indicators are retained.

**With 1,024 cycles the same rule succeeds at least 75.5% of the time for every starting angle and each radius** if the mean of exp(iδᵢ) has length C ≥ 0.98. This allows an arbitrary common rotation. Offsets within 0.2 radians of any one angle suffice by cos x ≥ 1 − x²/2. The guarantee concerns the whole run, so a small error per cycle that accumulates is a different constraint.

## Where identification fails

Suppose instead each offset lies within α of a common angle, for 0 ≤ α ≤ π/2. The sharp boundary for uniformly consistent classification by these records is **π/4**.

* Below π/4 the expected two-coordinate estimate has length RC. At radius one this is at least cos α, strictly above the steady maximum 1/√2. Steady lengths are at least cos α/√2, strictly above zero. Place cutoffs in the gaps. Each coordinate has variance at most 25/n for n cycles, so the probability of a length error exceeding any fixed positive gap tends uniformly to zero.
* At π/4, take starting angle zero. For radius one choose independent fair offsets ±π/4 per cycle. The cosine is always 1/√2 and the sine has mean zero. The second outcome has the same law for either offset, so averaging gives exactly the independent pair law of a steady radius 1/√2 at angle zero. All ordered transcripts match for every n. Any rule that succeeds with probability p on this steady path succeeds with probability 1−p on average over the competing paths. Some deterministic competing path therefore gives at most 1−p.

This is a worst-case result for the three radii. The intermittent source also has a zero-radius branch. The alias concerns its aligned branch only. A phase reference, another measurement or access to the jitter sequence could remove the ambiguity.

## Finite bound for the original cutoffs

Condition on the path. Each count is a sum of independent Bernoulli trials with unequal probabilities in [0.5,0.7]. The two counts are independent. Replacing each group by trials at its own mean gives the binomial problem with radius RC. The [integer calculation](square_jitter.py) partitions C into four intervals of width 0.005, using the [phase enclosures](square_dwell.py) on each. The resulting probabilities are at least 77.34% for steady and 75.66% for aligned. Zero stays unchanged.

To bound the cost of this replacement, average two probabilities p,q within a group. The change in their sum distribution is (p−q)²/4 times (1,−2,1). Convolve with the other 1,022 trials, split into two groups of 511. Each group's mass sequence is unimodal since convolution with a Bernoulli preserves a single sign change in first differences. Its first difference has absolute sum twice its peak. Thus the second difference of the convolution has absolute sum at most four times the product of the peaks.

Each trial is a fair coin with probability 3/5 and otherwise a biased coin. Conditional on the fair subset of size K, the peak is at most the central fair binomial mass, bounded by 1/√(K+1) for K from 0 to 511. By Cauchy–Schwarz each unconditional peak squared is at most E[1/(K+1)] ≤ 5/(3·512), by integrating (2/5+3t/5)^511 from zero to one.

The sum of squared deviations from the group mean falls by (p−q)²/2 per averaging. Repeatedly averaging the extremes converges to the mean since a positive limiting spread would force an unbounded total decrease. Across both groups the initial sum is 1024 R²(1−C²)/100 by the unit circle identity. Halving the absolute mass change for total variation and summing gives at most 0.00132. Subtracting this from 0.7566 still leaves more than 0.755. The [tests](test_square_jitter.py) check the peak inequalities, the alias law and the finite certificate.

## Change the game while keeping two preparations per cycle

Give the readers a fresh private fair choice of axis after the cycle offset is fixed. Measure **the same axis twice** on independent preparations with the same phase, using either the original time or the quarter-turn time. This requires simultaneous copies or a stable phase on replay. For a negative-product indicator B use U = 10B−6. If the selected component is z, the two U values have independent conditional means z. Their product W therefore has conditional mean z². Averaging over the axis gives R²/2 at every angle, even outside the arc model. The two competing paths above now have means 1/4 and 1/2.

This works because the original pair measured a mixed product while the random repeat measures the sum of squares in expectation. With one sample along each axis the mixed product can vanish at a nonzero radius. Choosing just one predetermined axis to repeat would also miss the orthogonal direction.

A conservative cost follows from E[U² | z] = 24−2z ≤ 26. Hence E[W²] ≤ 676. With independent choices and preparations conditional on a fixed arbitrary path, classify the sample mean by the nearest of 0, 1/4 and 1/2. Chebyshev bounds the error by 676·64/n, so 173,056 cycles suffice for 75% success. This is an upper bound, with no optimality claim. The original paired schedule cannot reach this worst-case guarantee at π/4 for any number of cycles.

[Changing the local measurement](SQUARE_LAG.md) removes the need to replay a phase if private timing shifts are available.
