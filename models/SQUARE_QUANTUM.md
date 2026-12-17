# A quantum memory for the hidden clock game

Apply a fair target sign, then n independent later ticks. A tick is idle with probability 1−q and otherwise carries an independent fair sign. Use the same two fixed updates throughout. Idle is identity. The reader knows the deadline and q, sees the entire final memory once, and has no input log or reference system. Put N = n+1 and let wₖ be the probability of k later active ticks. Assume 0 < q < 1.

The [classical game](SQUARE_IDLE.md) starts uniformly relative to an invariant measure on a set of measure 1/2. The quantum memory starts maximally mixed on half its finite Hilbert space and evolves by unitary conjugations. Both preparations have one bit of entropy deficit relative to their invariant reference. The classical bound allows arbitrary state dimension. This comparison grants different physical operations and places no computational cost on the final readout.

**Optimal bias** (twice accuracy minus one) is E|∑ wₖ Rₖ| classically for independent fair signs Rₖ and √(∑ wₖ²) quantum mechanically. The gap is strict for n ≥ 1 because the absolute signed sum is nonconstant. Exact quantum attainment requires and suffices with ⌈N/2⌉ qubits when memory is counted in whole qubits. The result concerns one prescribed deadline, with no approximation claim.

| Later ticks | Active probability | Classical accuracy | Quantum accuracy | Minimum qubits for quantum optimum |
|---:|---:|---:|---:|---:|
| 1 | 1/2 | 75% | 85.355% | 1 |
| 1 | 3/4 | 87.5% | 89.528% | 1 |
| 4 | 3/4 | 73.730% | 78.496% | 3 |
| 12 | 3/4 | 67.687% | 71.652% | 7 |

## A norm identity for two fixed gates

Write τ for trace divided by dimension d and use ‖H‖² = τ(H²) on Hermitian matrices. The initial state is (I+A)/d with A a traceless Hermitian involution. Write P,Q for the two conjugations and E=(P+Q)/2, D=(P−Q)/2. The difference between the conditional final states is 2F/d with

$$F=\sum_{k=0}^{N-1} w_k E^k D A.$$

The best binary bias is τ|F| by measuring its sign. This is at most ‖F‖, with equality exactly when F² is scalar.

Start Y₀=0 and feed Xⱼ=w_{N−j} A for j=1,…,N. Set Yⱼ=E Yⱼ₋₁+D Xⱼ and Zⱼ=D Yⱼ₋₁+E Xⱼ. Adding and subtracting these outputs gives P and Q applied to the corresponding input sum and difference. Since both preserve the norm,

$$‖Y_j‖²+‖Z_j‖²=‖Y_{j-1}‖²+‖X_j‖².$$

Now Y_N=F. Summing proves the upper bound, and attainment forces every Zⱼ to vanish.

## What exact equality forces

Because w_{N−1}>0, Z₁=0 forces EA=0. Thus Γ₁=DA=PA=−QA is an involution. Define Γⱼ=E^(j−1)DA. The remaining zero residuals successively imply DΓ₁=…=DΓ_{N−1}=0. Indeed the last term in Yⱼ is w_{N−1}Γⱼ and earlier axes have already been killed by D. Thus P and Q both send Γⱼ to Γⱼ₊₁ through the last required step. Every axis is an involution.

The conjugation QP⁻¹ flips Γ₁ and fixes Γ₂ through Γ_N. Apply it to F², which is scalar. Comparing both signs of the first term shows that Γ₁ anticommutes with the weighted remaining sum, and the remaining sum also has scalar square. Apply P⁻¹ to that remainder to obtain a shorter sum on Γ₁ through Γ_{N−1}. Repeat. At length two this forces Γ₁ to anticommute with Γ₂. In increasing order of length, all previously established anticommutators vanish and the new last coefficient is nonzero, forcing Γ₁ to anticommute with every later axis. Shifting by P gives all pairs. This argument uses only one full-support weight vector.

All 2^N ordered subset products of the axes are orthogonal under the complex trace inner product. A nonempty even product has zero trace by conjugation with a member. An odd proper product has zero trace by conjugation with a missing axis. For an odd full product use QP⁻¹. Distinct subset products reduce under adjoint multiplication to a signed nonempty product. Thus d² ≥ 2^N, giving the claimed qubit lower bound. The argument fixes this orbit geometry, leaving freedom in how the gates act elsewhere.

## Attaining the bound

For m=⌈N/2⌉ use 2m anticommuting axes. At site j use a string of Z before j, X or Y at j and identities afterwards. Pauli multiplication gives traceless Hermitian involutions and pairwise anticommutation. Let Ω be their ordered product. Conjugating by Ω negates each axis. For adjacent axes a,b the unitary Ω(a−b)/√2 swaps a and b and fixes all others. Compose adjacent swaps to make P a cyclic shift, and follow P by conjugation with ΩΓ₁ to make Q. This flips only the destination Γ₁. Start A at the last axis. The target sign selects ±Γ₁, then either active gate advances one position without a sign change through the deadline. Hence F²=(∑ wₖ²)I, proving equality.

For one later tick a single qubit starts on Y, goes to ±X, then either waits or advances to ±Y. At q=1/2 measure along the bisector. The gain comes from how the two possible addresses combine in one measurement. Both classical and quantum advantages still decay at order n^(−1/4) at fixed interior q.

## A near optimum does not give the same dimension certificate

Let R = √(∑ wₖ²) and b = τ|F|. Complete the sign of F arbitrarily by ±1 on its kernel to get M. The norm identity gives an exact error budget

$$2R(R−b)=‖F−RM‖²+∑_j‖Z_j‖².$$

In particular w_{N−1}² ‖EA‖² ≤ 2R(R−b). Dividing by a tiny weight can destroy this control.

For a concrete counterexample to a uniform inference, run the one-qubit construction past its second address. The two possible active gates send the last axis to opposite destinations, so averaging kills it. The achieved bias is √(w₀²+w₁²) for every n ≥ 1. The deficit in squared bias is at most Pr(K≥2)² ≤ [n(n−1)q²/2]² by counting pairs of active ticks. For q = 1/(100n) this is below 1/400,000,000 even as the exact qubit requirement grows without bound. This example changes the activity rate with the deadline. For fixed q there is also a substantial saving. Choose q < a < 1 and use m = ⌈an/2⌉ qubits. The same cyclic construction keeps precisely the terms k < 2m in F. The lost squared bias is at most Pr(K≥an)², bounded by [(1−q+q exp(t)) exp(−at)]^(2n) for any t > 0 by exponential Markov. The bracket starts at one with derivative q−a < 0, so the loss is exponentially small for suitable fixed t. Thus even at fixed activity rate an exponentially close score can use a fraction approaching a of the exact qubits. The [lossless delay construction](SQUARE_DELAY.md) gives matching order bounds for any fixed fraction below one.

## Scope and checks

Anticommuting observables are established tools in [parity-oblivious random access codes](https://arxiv.org/abs/1404.5153). [Suzuki's exact rigidity preprint](https://arxiv.org/abs/2612.05055) studies optimal encodings and measurements with a specified query label. Here a stream drives fixed gates and the address is unobserved. The derivation above does not assume those coding theorems or establish priority.

The [gate construction](square_quantum.py) uses Gaussian integer entries with a common normalization omitted. The [tests](test_square_quantum.py) verify both conjugations through three qubits, compare the actual weighted input words through three later ticks against the predicted perturbation and check small classical gaps. [Lean](SquareClifford.lean) verifies the reflection identity and the deduction of pairwise anticommutation given the suffix and shift hypotheses. The channel and dimension arguments remain written proofs.
