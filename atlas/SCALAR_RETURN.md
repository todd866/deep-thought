# One scalar response, arbitrarily many state directions

Consider one fixed differentiable update F, a baseline a with F(a) = a, a scalar readout g and one perturbation direction v. At step t record the derivative of g after t updates with respect to the starting perturbation at a. The sequence is a response across preparations. A raw trajectory through changing operating points is a different measurement.

Suppose this response is one at positive perfect squares and zero elsewhere. No finite-dimensional differentiable system of the stated kind produces the entire sequence. A reversible bilateral shift on a real sequence space does. A two-coordinate moving clock can produce the same sequence once we drop the fixed baseline.

## Why the measurement counts dimensions

The chain rule at equilibrium gives s(t) = r Aᵗ v, with A the derivative of F and r the derivative of g. For n delayed preparations and n later readings around step m ≥ n−1, form

    M[i,j] = s(m + i − j) = (r Aⁱ)(Aᵐ⁻ʲ v),    0 ≤ i,j < n.

This is a Hankel matrix with columns reversed. Its columns come from n vectors in the state space. If each entry differs from the identity by at most ε and n ε < 1, these vectors are independent. Indeed, a vanishing combination with coefficients b would imply |bᵢ| ≤ ε ∑ |bⱼ| in every row. Summing forces all coefficients to vanish. The strict threshold matters. Subtracting 1/n from every identity entry makes the row sums zero.

At m = k², take n = 2k−1. The previous positive square, when present, is 2k−1 steps away. The next is 2k+1 away. Only the diagonal sees the pulse. This yields an unbounded family of finite witnesses.

For example, suppose the response at step 100 is within 0.05 of one, and each other response at steps 82 through 120 is within 0.05 of zero. Then 19 × 0.05 < 1 forces at least 19 total state directions. The number of hidden directions depends on what else is observed. The error budget must cover derivative estimation as well as readout error. A fixed positive tolerance limits this particular certificate.

## Three ways to generate the data

* On the bilateral tape indexed by integers, shift the contents one place and read coordinate zero. The tape containing the pulse sequence on nonnegative indices gives the exact response. The inverse shifts back. This is an algebraic construction with no claim about finite energy or physical implementation.
* For any finite prefix of length N, load those N samples on a cyclic tape. A reversible linear permutation matches the prefix exactly. No finite prefix proves infinite dimensionality.
* Advance a real counter by one while retaining a real amplitude. Multiply the amplitude by the pulse at the nearest integer counter value. Around each sampled integer this readout is differentiable. It can jump between samples. The baseline moves, so the same derivative need not be applied at every step. The rule itself encodes the schedule.

[Lean](ScalarReturn.lean) verifies the rank bound, its finite noisy window, the fixed-point chain rule, the infinite obstruction and all three constructions. [Tests](test_scalar_return.py) check exact matrix examples and the singular perturbation. This complements [the return dimension bound](RETURN_DIMENSION.md) by reusing one scalar response at different lags.

Run sh atlas/check-scalar-return.sh and python3 -B -m unittest atlas.test_scalar_return.
