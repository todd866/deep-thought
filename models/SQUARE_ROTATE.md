# Rotate the addresses before exposing them to noise

The [local mixing bound](SQUARE_EXPOSURE.md) charged each address for the number of qubits in its Pauli string. That qualification matters. **Two devices can have the identical ideal address algebra and the same qubit count yet differ in their sensitivity to local noise.** At 4,096 later ticks, fair activity and independent retention λ = 0.999999 per qubit per active use, compare fractions of ideal advantage above chance.

| Noiselessly optimal design | Qubits | With local mixing |
|---|---:|---:|
| One Pauli string per address | 2,049 or more | Below 98.65% |
| Rotated addresses in blocks of 22 | 2,049 | Above 98.956% |

This refutes extending the earlier ceiling to all exact encodings. Both bounds concern ideal gates with one local mixing channel per use. The second line is a guarantee for the original readout. The [three-scale comparison](SQUARE_MULTISCALE.md) resolves the ordering for these specific designs.

## The signal seen by each noisy step

Use the [exact quantum reader](SQUARE_QUANTUM.md), with N = n+1 addresses. Normalize the binomial weights by uₖ = wₖ/√V where V = ∑wₖ². Use the normalized trace inner product. The ideal partial signals after step t of the weighted recursion, for 1 ≤ t ≤ N, are

$$Y_t = \sum_{j=1}^t u_{N-t+j-1} Γ_j.$$

Write H for the positive operator diagonal in the normalized Pauli basis with eigenvalues equal to Pauli weight. Local mixing is L = λ^H. The actual recursion starts at Z₀=0 and uses

$$X_t=E Z_{t-1}+u_{N-t} Γ_1,\qquad Z_t=L X_t.$$

These recursions compute the average signed perturbation over counts. They are not extra controls. Since E*Γ₁=0 and E*Γⱼ₊₁=Γⱼ for j < N by the two signed shifts, the final nominal score s = ⟨Y_N,Z_N⟩ satisfies

$$1-s=\sum_t ⟨Y_t,(I-L)X_t⟩.$$

Indeed before applying L the inner product increases by the incoming squared coefficient. Also ∑⟨Xₜ,(I−L²)Xₜ⟩ ≤ 1−‖Z_N‖² ≤ 1−s² by contraction and orthogonality. Apply Cauchy–Schwarz in the Pauli basis to get

$$(1-s)^2 ≤ A(1-s²),\qquad A=\sum_t ⟨Y_t,(I-L)(I+L)^{-1}Y_t⟩.$$

It follows that s ≥ (1−A)/(1+A). Only ideal partial signals enter A. This avoids assuming that noisy trajectories stay in the ideal address span.

## An exact 2,049-qubit construction

Partition the 4,097 axes into 187 consecutive groups of at most 22. Assign each normalized block average to a Pauli string of weight five. Assign an orthonormal basis of the within-block differences to deeper strings. Use the [ternary construction](SQUARE_EXPOSURE.md) with 187 leaves at depth five, 312 at eight and 3,600 at nine. To obtain it, leave 187 of 243 depth-five leaves unchanged and expand the rest to depth eight. Expand 1,200 of those 1,512 leaves once more. The resulting 4,099 leaves use 2,049 internal vertices. Use one spare leaf as the input axis and omit the other. Orthogonally rotating pairwise anticommuting axes preserves their relations. Plane rotations are implemented by products of two reflections, so the [signed shift gates](SQUARE_QUANTUM.md) are still available.

For any block of b entries, squared distance from the mean is the sum of all squared pair differences divided by b. Expand differences along the path and use Cauchy–Schwarz. At a cut after i entries the coefficient of the squared adjacent difference is at most i(b−i)/2 ≤ b²/8. With u_{n+1}=0 the total adjacent energy of the ideal partial signals is at most

$$\sum_{k=0}^n(k+1)(u_{k+1}-u_k)^2 = 1.$$

For fair activity, extend by u_{−1}=0. The squared differences are symmetric about (n−1)/2. Their sum is 2/(n+1), since ∑uₖuₖ₊₁ = binom(2n,n−1)/binom(2n,n). The omitted k=−1 term has zero multiplier. Thus the difference directions carry at most 22²/8 = 60.5 of the total energy W = ∑‖Yₜ‖² = ∑(k+1)uₖ² = 2,049. With a(h)=(1−λ^h)/(1+λ^h), use A ≤ W a(5) + 60.5[a(9)−a(5)]. The [rational certificate](square_rotate.py) gives s ≥ 0.98956769.

## How far can any exact encoding go at the onset of noise?

Put λ=exp(−ε). For each fixed exact device the initial loss slope of relative bias is

$$D=\sum_t ⟨Y_t,H Y_t⟩.$$

This follows by differentiating the score identity at zero noise, where Xₜ=Yₜ. Even reoptimizing the final reader gives the same derivative. The normalized ideal output Y_N is an involution with no zero eigenvalues, so the derivative of its trace norm uses its sign, Y_N. Gates remain fixed as noise is varied.

Diagonalize G=∑ |Yₜ⟩⟨Yₜ| on the real address span. Its orthonormal eigenvectors Bⱼ are anticommuting involutions, with eigenvalues gⱼ summing to W. Each gⱼ ≤ 1/V since the matrix of partial signals is a restriction of convolution by u, up to index reversal, and its operator norm is at most ∑uₖ = 1/√V by the triangle inequality for shifts.

Write hⱼ=⟨Bⱼ,H Bⱼ⟩. In a random product state choose each Bloch coordinate independently ±1/√3. Distinct Pauli strings then have uncorrelated expectation products, with mean square 3^(−weight). The sum of squared expectations of the Bⱼ is at most one in every state by anticommutation. Averaging and applying convexity to the squared Pauli coefficients gives ∑3^(−hⱼ) ≤ 1. Hence

$$3^{-D/W} ≤ \sum_j (g_j/W)3^{-h_j} ≤ 1/(WV),\qquad D ≥ W\log_3(WV).$$

For fair activity W=(n+2)/2 and V has order n^(−1/2). The bound is asymptotically tight to leading order. Use block length floor(√n/log n) for large n. Reserve one leaf per block at depth ⌈log₃(2·number of blocks)⌉ and expand the remaining half or more of the tree to depth ⌈log₃(4N)⌉, leaving enough difference and spare axes. The block means cost (1/2+o(1))log₃ n per unit energy. The differences carry o(W) energy by the adjacent bound and cost O(log n) per unit. Therefore the minimum initial slope over exact devices is (1/2+o(1))W log₃ n. Individual Pauli addresses cost (1+o(1))W log₃ n by the earlier prefix bound and a balanced tree. This factor of two compares derivatives at zero noise. It is not a uniform finite-noise expansion.

[Tests](test_square_rotate.py) check the tree dimensions, gradient identity, block inequality on short vectors, a rotated four-address recursion with exact rationals and the numerical comparison. The general proofs remain written mathematics.
