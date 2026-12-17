# The same memory size can win or lose

In the [hidden-clock game](SQUARE_QUANTUM.md), a reader tries to recover a sign after 4,096 later ticks, each independently active with probability 1/2. Apply [local depolarization](SQUARE_EXPOSURE.md) with retention λ = 0.999999 once per active update including the target write. Gates are otherwise ideal and idle ticks do nothing.

| Layout | Qubits | Fraction of ideal advantage above chance retained |
|---|---:|---:|
| [Groups of 22](SQUARE_ROTATE.md) | 2,049 | 98.9567–98.9809% |
| [Paired delay](SQUARE_EXPOSURE.md) | 28 | 99.0916–99.1838% |
| Nested groups of 96, 48 and 24 | 2,049 | 99.2423–99.3873% |

Each interval brackets the best final readout for those fixed gates. Both large designs attain the noiseless optimum. The ideal success rate is only about 54.6945%. These comparisons concern the surviving margin above 50%. No cost is assigned to the complexity of implementing the gates. The unrestricted optimum with noise remains open.

## A ceiling that allows the reader to change

For these implementations the two conjugations preserve the span of the chosen Pauli strings, including the input. Local mixing L preserves that span too. Every string has weight at least h, respectively 5, 4 and 3. Thus LP and LQ divided by r = λ^h are contractions in normalized Hilbert–Schmidt norm. In the [two-gate norm identity](SQUARE_QUANTUM.md) the sum of the two squared output norms is now bounded above by the input sum, by applying the contractions to the sum and difference. Use coefficients wₖ r^(k+1) to restore the removed factors. The optimal normalized trace norm is bounded by the Hilbert–Schmidt norm.

Consequently the squared fraction retained is at most E λ^J, with J = 2h(K+1) and probability of K=k equal to binom(n,k)²/binom(2n,n). This hypergeometric law gives mean J = h(n+2) and variance (2h)² n²/(4(2n−1)). For ε = 1−λ use the Taylor upper bound 1−Jε+J(J−1)ε²/2. This gives the three upper endpoints rounded outward.

## Protect the directions used most often

Take N = n+1 = 4,097 address axes. For the first 2,112 addresses assign the 22 normalized group means of length 96 to weight-three leaves. Assign the 22 normalized differences between halves to weight five and the 44 differences within halves to weight six. Complete this orthonormal basis with deeper leaves. The [rotation argument](SQUARE_ROTATE.md) preserves anticommutation and supplies the gates.

In a full ternary tree keep 22 of 27 leaves at depth three. Expand the other five to depth five, keep 22 of 45 there, then keep 44 of 69 at depth six. Expand the remaining 25 to depth ten. Of those 2,025 leaves split 993 once more. This gives 4,099 leaves on 2,049 internal vertices. Reserve two deep leaves for the input and an unused axis.

Put uₖ = binom(n,k)/√binom(2n,n), extended by zero. The partial signal at step t has entries u_{N−t+i} for zero-based address i. Summing squared projections onto the first b normalized block means of width ℓ over t = 1,…,N gives

$$P(ℓ,b)=\sum_{j=0}^n \min(b,1+\lfloor j/ℓ\rfloor)\left(\sum_{i=0}^{ℓ-1}u_{j+i}\right)^2/ℓ.$$

Indeed the start index j = N−t+mℓ occurs once for each block number m from zero to b−1 with mℓ ≤ j. The nested projections have energies a = P(96,22), b = P(48,44), c = P(24,88). Orthogonality gives energies a, b−a, c−b and 2049−c, approximately 1522.53, 354.13, 125.71 and 46.64. Weight these by (1−λ^h)/(1+λ^h) with h = 3, 5, 6 and 11 to bound the exposure A from above. The nominal reader retains at least (1−A)/(1+A). The other two lower bounds come from the linked constructions.

Run `python3 -B -m models.square_multiscale` for the [rational bounds](square_multiscale.py). [Tests](test_square_multiscale.py) compare with direct small sums and check the tree and strict ordering. The general argument is written mathematics.
