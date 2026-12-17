# Local mixing can reverse the ranking of two memories

In the [hidden-clock game](SQUARE_QUANTUM.md), apply independent single-qubit depolarization after every active gate, including the write. On each qubit the channel retains fraction λ of the input and replaces the remainder by the maximally mixed qubit, discarding its correlations. Idle is still identity. A Pauli string of weight h (number of nonidentity sites) is multiplied by λ^h. The [global mixing model](SQUARE_TUNING.md) instead used one common attenuation for every traceless operator.

For n = 4,096, q = 1/2 and λ = 0.999999, the following bounds are fractions of the ideal, noiseless advantage above chance.

| Design | Qubits | Before noise | With local mixing |
|---|---:|---:|---:|
| Exact noiseless optimum with individual Pauli addresses | At least 2,049 | 100% | Below 98.65% |
| Paired delay with uniform weight four | 28 | At least 99.9112% | Above 99.09% |

The first bound allows redesign of the readout and any memory size. It assumes the two gates are noiselessly optimal and each address observable is a single Pauli string. The delay keeps its nominal readout. This is a strict reversal in a specified noise model. It does not bound general non-Pauli exact encodings. Gates are ideal, with noise once per active use regardless of gate complexity. No protected auxiliary memory, resets or correction rounds are supplied.

## A cost for every prefix

Write Γ₁,…,Γₙ₊₁ for the [exact address orbit](SQUARE_QUANTUM.md). These Hermitian involutions anticommute pairwise. If their weights are hᵢ, every prefix satisfies ∑ 3^(−hᵢ) ≤ 1. This is the product-state argument behind the [ternary-tree mapping of Jiang et al.](https://arxiv.org/abs/1910.10746). In the product of qubit states with Bloch vector (1,1,1)/√3 the squared expectations are 3^(−hᵢ). For any state, the linear combination of the axes weighted by their expectations has square equal to the sum of squared expectations times identity. Nonnegative variance bounds that sum by one. [Weighted ternary trees](https://cpl.iphy.ac.cn/article/10.1088/0256-307X/42/10/100001) also arise in Hamiltonian encoding. Here the cost accumulates in address order.

Let Hⱼ be the total weight of the first j axes. For l = floor(log₃ j), the line through the adjacent powers at l and l+1 lies below 3^(−h) at every integer h. Hence

$$ H_j ≥ lj + ⌈3(j−3^l)/2⌉.$$

The target with k later active inputs traverses k+1 axes, so its attenuation is λ raised to Hₖ₊₁. There is no leakage to other directions because every axis is a channel eigenoperator. With wₖ the active count probabilities, anticommutation makes the optimal squared relative bias exactly

$$ \sum_k w_k² λ^{2H_{k+1}} / \sum_k w_k².$$

At j=1,970 the prefix cost is at least 13,682. Bound all earlier attenuation factors by one and all later ones by the value at this cut. The [rational calculation](square_exposure.py) gives relative bias below 0.986415.

## Compress before exposure

Grow a ternary tree breadth first for 27 internal vertices. Give each its own qubit, and label the three child choices X,Y,Z. Each leaf defines a string by multiplying the choices along its path. Two leaves anticommute at the first split and have disjoint suffixes. All 55 leaves have depth three or four. Multiply each short string by Z on one additional qubit. This keeps every anticommutator unchanged. Take 54 axes of weight four for the [52-section delay plus port and spare axis](SQUARE_TUNING.md).

On their span each channel use now multiplies the signal by exactly λ⁴. For the fixed nominal reader the loss of normalized bias is at most the relative Euclidean norm of the weight change by the [norm recursion](SQUARE_QUANTUM.md). With fair activity the normalized squared weights are binom(n,k)²/binom(2n,n), the law of the number K of marked items when drawing n of 2n items with n marked. Thus the loss is bounded by

$$ \sqrt{E[(1−λ^{4(K+1)})²]} ≤ 4(1−λ)\sqrt{(n/2+1)²+n²/(4(2n−1))}.$$

Subtracting this from the certified nominal fraction gives at least 0.990916. The ideal squared norm has not been renormalized after the channel.

## A scaling difference

Fix 0 < q < 1 and c > 0. Set λ = exp(−c/(n log n)) with natural logarithms. Under normalized squared binomial weights K/n tends in probability to q. Indeed outside a fixed neighbourhood the original binomial tail is O(1/n) by Chebyshev, while the sum of squares is of order 1/√n. The prefix inequality gives Hⱼ ≥ j log₃ j by convexity. Consequently the best asymptotic fraction for the exact Pauli class is at most exp(−cq/log 3). A breadth-first tree with O(n) leaves has maximum depth log₃ n + O(1), attaining this limit.

For any fixed ε > 0 the [compressed construction](SQUARE_DELAY.md) achieves nominal fraction at least 1−ε on O(√n) axes. Use a breadth-first tree of that order, padding as above to common weight (log₃ n)/2 + O(1). Extra unused axes can be added to reach this size. The attenuation converges in squared-weight mean square to exp(−cq/(2 log 3)) by boundedness and the same concentration. Applying the contraction inequality to the difference from this constant attenuation yields a limiting lower bound (1−ε) exp(−cq/(2 log 3)). For sufficiently small fixed ε this strictly exceeds the exact Pauli limit. This comparison permits choosing the family for the specified c.

[Tests](test_square_exposure.py) check all 1,485 pairs of padded axes, small prefix profiles, squared-weight moments and the finite reversal with integer bounds. The general proofs are written mathematics. The construction supplies the tree and physical noise basis explicitly.

[Rotating the address basis](SQUARE_ROTATE.md) beats the individual-string ceiling while preserving the noiseless optimum.
