# How many phase choices survive measurement?

At fixed smoothness and precision, restricting the allowed patterns can increase the number of messages recoverable without error. It does so by sacrificing close alternatives. The receiver must know the restriction.

## Collective readout

Consider one real waveform on a phase circle, with coefficients x_j in the orthonormal basis √2 cos(jθ), j ≥ 1, of the even zero-mean subspace. Phase needs no clock. Bound the mean squared phase derivative by ∑ j² x_j² ≤ R². This has no automatic conversion to joules. Excluding the free constant mode matters.

An exact smooth state can encode an infinite sign sequence via x_j = ±c 2⁻ʲ with c chosen to saturate the bound. For a finite record, suppose the receiver sees the entire waveform once with total RMS error at most δ > 0. Two possible states are unambiguously distinguishable precisely when their distance exceeds 2δ. Otherwise their midpoint is compatible with both.

* **One sign per bit.** With every sign combination allowed at fixed magnitudes, each magnitude must exceed δ because single flips are allowed. This also suffices. The cheapest N modes are 1 through N, so N bits are possible exactly when δ² N(N+1)(2N+1)/6 < R². Equal magnitudes on those modes attain feasibility. The count grows as (R/δ)^(2/3).
* **Joint patterns.** Take n = 8k ≤ R/(3δ), k a positive integer. Give every mode from 1 to n the same magnitude a = R/√(∑ j²), summing over these modes. Repeatedly select a remaining sign word and remove all remaining words within k flips. Each ball contains at most 2^(6k) words since multiplying its size by 2^(7k) gives at most ∑ binom(n,i) 2^(n−i) = 3^n ≤ 2^(13k), with the sum over all i. Covering the cube therefore takes at least 2^(2k) centres. Any two differ in h > n/8 signs. Their squared distance 4ha² exceeds 4δ² since n³a² ≥ R² ≥ (3nδ)². All centres share exactly the same power spectrum.

For R/δ = 24,000 the independent scheme tops out at 1,199 bits. The joint construction guarantees at least 2,000 bits on 8,000 modes. Each amplitude is about 0.058δ. A single sign can be hidden, while the allowed patterns remain distinguishable. If error were bounded separately by δ on every coefficient, zero would be compatible with every word in this example.

## Upper bound

For any finite set of M robust messages in the same space take n = ⌈2R/δ⌉ with R ≥ δ. Each discarded tail has norm at most R/(n+1) < δ/2. Projections are therefore more than δ apart. Disjoint Euclidean balls of radius δ/2 around them lie inside the ellipsoid of weighted norm at most R+nδ/2 ≤ nδ. Its semiaxes are nδ/j. Comparing volumes yields M ≤ (2n)^n/n! ≤ (2e)^n, using the integral of log x from 1 to n to bound log(n!) below. Thus the optimal robust bit count grows linearly in R/δ as the ratio grows.

## Scope

[Lean](Resolution.lean) checks the square sum, ball bound, count given coverage, separation inequality and single-coordinate midpoint. The greedy construction, Fourier interpretation and volume argument are mathematical reasoning here. [Tests](test_resolution.py) exhaust the 8- and 16-mode cubes and check the large example by exact inequalities.

This is worst-case distinguishability. [Average information](POINTER.md) needs a probability law. A magnitude-only detector sees identical outputs for every centre, hence zero information even with perfect precision. A phase-sensitive detector can read the joint code. Neither reversible dynamics selecting that code nor physical inaccessibility to every possible detector follows.

## Biological comparison

[Stopfer et al. (1997)](https://www.nature.com/articles/36335) disrupted neural synchrony in honeybees. Discrimination suffered for similar odours and survived for dissimilar ones. This motivates a stronger control. Independently shift each recorded neuron around a periodic window, preserving its spike count and power spectrum. Compare with a common shift of all neurons and evaluate held-out odour discrimination. A selective loss under independent shifts would implicate relative timing. Pharmacological desynchronisation alone does not implement this control or establish the model's error budget.

## Unknown phase origin

Can the code survive a common rotation when the observer has no phase zero? The earlier greedy code need not. Two words related by flipping exactly the odd harmonics are far apart in Hamming distance but differ by a half-turn. Independent rotations of every harmonic would identify *all* the words.

Under one common rotation the answer is yes for a redesigned code. Retain n = 8k, k ≥ 1, a and R ≥ 3nδ as above. Allow the observation to contain both sine and cosine components. Compare two sign words s,t modulo rotation using

    D² = min over θ of 2a² ∑ (1 − s_j t_j cos(jθ)).

This is the squared distance between compact rotation orbits. Separation greater than 2δ permits unique decoding by nearest orbit. A midpoint obstructs uniform recovery at equality or below.

For fixed s, partition [0,π] at zeros of cos(jθ). Reflection covers the rest of the circle. There are at most C = 1+n(n+1)/2 open intervals since harmonic j contributes j zeros. On each interval round the rotated word to the signs of s_j cos(jθ). At a boundary take either neighbouring interval as a whole. Every mismatch with t costs at least 2a², including ties. Thus D ≤ 2δ requires some interval with h ≤ n/8 mismatches, since

    2ha² ≤ 4δ²,    a² ≥ 9n²δ² / ∑ j² ≥ 18δ²/n.

The last inequality uses n ≥ 4. Each interval excludes at most 2^(5k) words, by weighting the binomial sum through k by 4^(7k) and using 5^(8k) ≤ 2^(19k). Greedily select a word and discard all remaining words within orbit distance 2δ. Coverage gives at least 2^(3k)/C centres. The cost of handling an unknown origin in this counting argument is at most log₂ C bits.

At n = 8,000 we have C = 32,004,001 < 2²⁵. This guarantees **2,975 bits** with the same spectrum and noise budget. The improvement over 2,000 comes from a sharper counting bound that also applies with known origin. Removing the reference cannot increase capacity.

[Lean](OrbitReadout.lean) checks the mismatch cost, radius inequality, weighted binomial estimate and finite cover bound. The orbit geometry, interval decomposition and greedy existence argument are given here. [Exact tests](test_orbit_readout.py) enumerate the eight-mode phase cells and check the large count. No efficient decoder or biological implementation is assumed. This removes the need for a phase origin while retaining access to the whole waveform and its harmonic labels. It does not derive time.

## A constructive pair reader

The 2,975-bit existence result leaves decoding open. Here is a different code with an explicit polynomial-time reader for 873 bits at the same R/δ = 24,000. It tolerates independent changes of phase origin **between pairs**, provided the two harmonics in each pair remain related.

Use orthonormal sine and cosine coefficients packaged as complex numbers. Within each pair of frequencies j and 2j send

    z = a u,   w = b a u²,   |u| = 1,   b ∈ {−1,+1}.

Read the sign of Re(z² conjugate(w)), assigning ties to +1. Rotating the pair by (v,v²) preserves the score. The noiseless score is b a³. Even if u is independently uniform on the circle, making each individual coefficient statistically independent of b, their joint value reveals b. Independent rotations *within* the pair can erase it.

### Sharp local threshold

Multiply the second measurement by the true b for analysis only. Rotate so the measured first component is real r. The true pair now has the form a(c+is), a(c+is)². Write the measured second component as p+iq. A wrong decision with r nonzero implies p ≤ 0. If r is zero the first component alone costs a² in squared error. Otherwise with t = s² the squared error is at least

    a² [t + max(1−2t,0)²] ≥ 7a²/16.

For t ≤ 1/2 complete the square to get 7/16 + 4(t−3/8)². Above 1/2 the first term suffices. At t = 3/8 set r = ac, p = 0 and q = 2acs. This reaches a tie, and an arbitrarily small negative p forces a strict error.

### Population correction

Choose the first 1,023 positive integers j whose exponent of 2 is even. Their doubles have odd exponent, so all 2,046 modes are distinct. In units δ = 1, take a² = 24000² / 4015624955 where the denominator is ∑ 5j². Thus a ≈ 0.379 and every single mode is below the noise radius. Summing the local threshold over disjoint pairs bounds the error count by floor(16/(7a²)) = 15.

The [reader](pair_reader.py) uses binary BCH parity checks over the field with 1,024 elements. Label positions by all nonzero field elements x. Set the sums of x^j over positions with bit one to zero for odd j from 1 to 29. Squaring supplies the even checks through 30. At most 150 binary constraints leave at least 873 bits. Column elimination produces 873 basis words with unique message positions.

For d ≤ 15 flipped positions the received sums S_j are exactly their power sums. The matrix with entries S_(i+j+1) for 0 ≤ i,j < d factors as V diag(x) Vᵀ with V the Vandermonde matrix on the errors. It is invertible, and larger such matrices are singular. Starting at size 15, solve the first nonsingular system with right side S_(i+d+1). In characteristic two its solution gives the low coefficients of the monic polynomial with those d roots, by substituting each root into the recurrence. Scan all positions for roots, correct, and verify the checks. Zero errors give the constant polynomial 1. Beyond the guaranteed radius silent miscorrection is possible.

[Lean](PairReader.lean) verifies rotational invariance, the local inequality and the equality calculation. The finite-field argument and global sum are given here. [Tests](test_pair_reader.py) verify the field cycle, dimension, disjointness, integer budget and decoding at each error count through 15, including an end-to-end perturbation causing 15 wrong signs. The implementation uses floating point for the front end. The bound assumes exact scores, access to resolved harmonic pairs and a shared codebook. It does not explain how a physical population learns those constraints.
