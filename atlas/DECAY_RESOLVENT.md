# The calibrated threshold as a scalar root

For the 100-step target with a = 1/20, the smallest uniform error achievable with a unit starting vector and at most 100 real dimensions satisfies

    0.009056162522875 < ε* ≤ 0.009056162522876.

This closes the numerical gap in [the calibrated bounds](CALIBRATED_DECAY.md) for this example. The general argument below is a paper proof. [DecayIntervals](DecayIntervals.lean) verifies the interval minimisation. [DecayGreen](DecayGreen.lean) proves the matrix decomposition and uniqueness of the minimising signs under explicit recurrence hypotheses. [The integer certificate](decay_resolvent.py) checks the bracket independently of floating-point arithmetic. The full matrix argument has not been formalised in Lean.

## Why a scalar equation suffices

Let N ≥ 1, m = N+1 and 0 ≤ a < 1. Use indices 0 through N. Write Tᵢⱼ = a^|i−j|, sᵢ = (−1)^i, and M = T + εI. The threshold is the unique positive root of

    ε sᵀ M⁻¹ s = 1.

T is positive definite by the independent residual construction in [SilentDilation](SILENT_DILATION.md). In an orthonormal eigenbasis of T each contribution to the left side is a nonnegative weight times ε/(λ+ε), where λ > 0. The weights sum to m. Hence the function is continuous and strictly increasing from zero to a limit m > 1.

For any admissible Gram matrix G, the diagonal is one and each off-diagonal error is at most ε in absolute value. For any real vector x, choose signs σ so σᵀx is the sum of the absolute entries. Then

    xᵀGx ≥ xᵀMx − ε(σᵀx)²
          ≥ xᵀMx (1 − ε σᵀM⁻¹σ).

The second line is Cauchy–Schwarz in the M inner product. The sign maximisation below shows that s gives the worst case. Below the root every G therefore has full rank m.

At the root take G = M − ε ssᵀ. Its diagonal is one. Its lag-k entry for k ≥ 1 is a^k − ε(−1)^k. Conjugation by M⁻¹ᐟ² gives identity minus a unit rank-one projection, so G is positive semidefinite of rank N. Choose real Gram vectors in N dimensions. The first N vectors and last N vectors have the same Gram matrix because entries depend only on lag. Shifting the first list to the second defines an isometry on their spans, including when there are linear dependencies. Extend orthonormal bases to get one orthogonal update. The first vector is a unit starting state. This attains the root and remains feasible at any larger tolerance.

## Why alternating signs are worst

Put H = (I + ε T⁻¹)⁻¹. Since ε M⁻¹ = I − H, maximising the signed quadratic form on the left is equivalent to minimising σᵀHσ. For a = 0 or ε = 0, H is scalar. Otherwise direct multiplication gives T⁻¹ tridiagonal with entries 1 at the diagonal endpoints, 1+a² on the interior diagonal and −a on the two adjacent diagonals, all divided by 1−a².

Write A = H⁻¹. Its off-diagonal entries adjacent to the diagonal are −b with b = εa/(1−a²). Its endpoint diagonal d₀ exceeds b and its interior diagonal d exceeds 2b. Define

    L₀ = 1,   L₁ = d₀/b,   Lᵢ₊₁ = (d Lᵢ − b Lᵢ₋₁)/b.

These terms are positive and strictly increasing. In each column of H the rows above the diagonal obey the homogeneous recurrence from AH = I, including the initial boundary condition. Thus Hᵢⱼ = Lᵢ H₀ⱼ for i ≤ j. Symmetry under reversing the indices and transposition gives H₀ⱼ = L_{N−j} H₀N. The constant H₀N = H₀₀/L_N is positive.

For i ≤ j take the mixed difference

    wᵢⱼ = Hᵢⱼ − H_{i−1,j} − H_{i,j+1} + H_{i−1,j+1}

with outside entries zero. It equals H₀N times the product of two nonnegative increments of L, setting L_{−1} = 0. Summing these differences over intervals containing both indices recovers each matrix entry by telescoping. Therefore

    σᵀHσ = Σ_{i≤j} wᵢⱼ (σᵢ + ⋯ + σⱼ)².

Every odd-length sign sum has absolute value at least one. Every even-length sum has absolute value at least zero. Alternating signs attain all these minima simultaneously.

## When the worst pattern is unique

For positive a and ε, the recurrence gives strictly increasing positive L. Every interval weight is then strictly positive. A repeated adjacent sign has squared sum four on that pair, while alternation has zero there. No other interval can compensate for the increase. Thus the only minimising sign vectors are the two global choices of alternating phase. They give the same rank-one matrix ssᵀ. This uniqueness concerns the sign optimisation. It does not classify all possible error processes.

The Lean structure `Green` assumes symmetry under transpose and reversal across the opposite diagonal, a positive leading diagonal entry, and the two homogeneous column equations above the diagonal. With b > 0, d > 2b and d₀ > b, Lean derives the factorisation, exact finite quadratic sum, minimum and uniqueness. The derivation of these hypotheses from the specified inverse matrix, the scalar root argument and the rank comparison remain on paper. When a or ε vanishes the strict hypotheses fail and the sign minimum is degenerate.

## Reproduction and scope

Run `python3 -B atlas/decay_resolvent.py`. It checks all sign patterns for horizons 1 through 6 at selected parameters, plus exact roots for a = 0 and N = 1. For the 100-step bracket it uses integer tridiagonal elimination and checks the residual equations. At both endpoints it also constructs the scaled inverse, verifies the full matrix product, checks every interval weight and verifies the alternating quadratic value. Run `atlas/check-decay-intervals.sh` for the seven interval checks and `atlas/check-decay-green.sh` for the 15 matrix and uniqueness checks. Both audit axioms.

The threshold concerns a calibrated deterministic overlap trace under one fixed orthogonal update. It does not estimate statistical confidence or infer a physical dimension without those assumptions.
