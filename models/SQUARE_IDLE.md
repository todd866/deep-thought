# When a reversible tape loses its clock

Can a reader recover a past sign from the entire present state? The answer depends on what happens during a wait. This is a single read at a deadline, a weaker requirement than [displaying the correct sign continuously](SQUARE_AREA.md).

Use a probability space with two fixed invertible updates for + and − preserving the same measure μ. Start from μ conditioned on a known set B of measure v > 0. Apply a fair target sign once. At each of n subsequent ticks independently apply a fresh fair sign with probability q, otherwise wait. All inputs are independent of the start. The reader knows n, q and the device, sees its final state and gets no input log. The preparation need not show a blank. For the [winding selector](SQUARE_LATCH.md) this times the experiment from the first qualifying pair, with q = 3/4.

**If waiting is identity and v = 1/2, the optimal accuracy over all such devices and readers is**

$$\frac{1+E|\sum_{k=0}^n w_k R_k|}{2},\qquad
w_k=\binom nk q^k(1-q)^{n-k},$$

where the Rₖ are independent fair signs. A single reversible infinite tape achieves this at every deadline with a deadline-dependent reader. For 0 < q < 1 fixed, the advantage above chance decays as n^(−1/4). If waiting also moves the tape, the right reader can instead recover the sign perfectly at every known deadline.

| Later ticks | Best accuracy when waits do nothing, q = 3/4 |
|---:|---:|
| 0 | 100% |
| 1 | 87.5% |
| 2 | 78.125% |
| 4 | 73.730% |
| 8 | 69.804% |
| 12 | 67.687% |

## Upper bound by running the device from equilibrium

First remove the waits. Let aₖ(g) be the expected target sign times a fixed bounded guess g in [−1,1] after k further active inputs. This is twice success minus one for a sign guess. In a separate experiment start from μ and run n+1 independent active inputs Cⱼ, with states Sⱼ after each update. Every Sⱼ has law μ even conditional on the entire input sequence, by invariance. For j = n+1−k,

$$a_k(g)=E[g(S_{n+1}) C_j (1_B(S_{j-1})/v-1)].$$

The indicator reweights the state just before input j to the desired start. The subtracted term is zero since the final state is independent of Cⱼ in this equilibrium experiment. For v = 1/2 the factor multiplying Cⱼ is a sign determined before that input arrives. Hence the products are independent fair signs, by conditioning successively on the past. They need not be independent of the final state.

A wait that leaves the state unchanged makes the deadline bias exactly ∑ wₖ aₖ(g), since only the binomial count of active inputs matters. Use the identity above for all k in the same equilibrium experiment. Bounding the final guess by one proves the stated upper bound, including readers optimized separately at each n.

For any fixed v, the products are orthogonal with squared norm (1−v)/v. Thus the bias is at most √(((1−v)/v) ∑ wₖ²). This includes arbitrary state dimension and requires a common invariant probability and the stated preparation. It gives no uniform decay if preparation precision increases with the deadline.

## A device that attains the bound

Use a two-sided sequence of independent fair signs under product measure, prepared by fixing cell zero to +. An active input multiplies cell zero by the incoming sign and shifts the tape one cell right. Both operations are invertible and preserve product measure. With k later active inputs the target is in cell k+1. All other cells are independent fair signs even conditional on k and the target. The conditional probability density relative to an unprepared tape for target s is therefore 1 + s ∑ wₖ tape[k+1]. Guess the sign of the weighted sum, breaking ties arbitrarily. This attains the bound. For a single finite deadline, a circular tape with n+2 cells suffices.

If every idle tick shifts right as well, the target always sits at n+1. A reader told the number of active steps in the identity-wait experiment can likewise find it. In both examples each controlled trajectory is invertible. Losing track of the address limits inference.

## Why the exponent is one quarter

Write V = ∑ wₖ² and Z = ∑ wₖ Rₖ. Then E Z² = V and E Z⁴ ≤ 3V² by expansion. Hölder and Cauchy–Schwarz give √(V/3) ≤ E|Z| ≤ √V. For fixed interior q, V has order n^(−1/2). Indeed, at least three quarters of binomial mass is within two standard deviations, giving the lower bound by Cauchy–Schwarz. For the upper bound integrate the squared absolute generating function around the unit circle. Only equal powers survive, so V is the average of (1−4q(1−q)sin²(t/2))^n on [−π,π]. Using sin(|t|/2) ≥ |t|/π bounds this by a Gaussian integral of order n^(−1/2). At q = 0 or 1 the address is known.

## A fixed display has a stricter limit

Even if wait is another fixed measure-preserving bijection, any one fixed guess function loses correlation at late times. In the equilibrium identity use the actual three-symbol process and replace Cⱼ by the signed input (zero on wait) divided by q > 0. Conditioning on an active input at j gives the same target experiment with k later **ticks**. The orthogonal products now have squared norm (1−v)/(qv). Bessel's inequality bounds the sum of squared biases across all delays by (1−v)/(qv) for that one reader. Thus the moving tape's perfect retrieval depends on a changing address. This does not preclude perfect storage from zero-volume preparations.

[Exact enumeration](square_idle.py) evaluates small deadlines. The [tests](test_square_idle.py) evolve both tape laws, optimize the final decision for every pair of four-state permutations through four later ticks, and check the moment bounds. The general proofs are written arguments.

[Quantum memory under the same hidden clock](SQUARE_QUANTUM.md) yields a different optimal bias and a constraint on the exact memory dimension.
