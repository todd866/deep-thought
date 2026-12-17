# How many address directions are useful?

At a fixed active probability 0 < q < 1, give the [hidden-clock reader](SQUARE_QUANTUM.md) about C√n independent signal directions for n later ticks. The best limiting **squared fraction of optimal bias** is

$$\operatorname{erf}(πC\sqrt{(1-q)/q}).$$

A cascade restricted to [single real delay sections](SQUARE_DELAY.md), even with different settings, can reach only erf(C√((1−q)/q)). Pairing coordinates allows the larger limit. Here erf(x) is twice the integral of exp(−u²) from zero to x divided by √π.

The dimension counted here is the real span of the possible signed perturbations E^k DA, 0 ≤ k ≤ n. A Clifford implementation uses one qubit per two available axes, rounding up. General quantum memories can have more observable directions per qubit. The sharp constant here therefore concerns signal rank. The earlier entropy bound on qubits still applies.

## Why there is a ceiling

Use normalized Hilbert–Schmidt norm and put vₖ=E^k DA. The map T taking coefficients to ∑ xₖvₖ is a contraction by the [norm recursion](SQUARE_QUANTUM.md) with arbitrary reversed input coefficients. Its rank is at most m. E itself is a contraction. Write wₖ=Pr(Bin(n,q)=k), V=∑wₖ² and b for achieved bias, so b ≤ ‖Tw‖. Assume m/√n tends to C > 0.

Truncate w to the integer interval [l,h] within n^(3/4) of nq, obtaining u. Chebyshev gives omitted mass O(n^(−1/2)), hence ‖u−w‖₂=o(√V) since V has order 1/√n. Translate u left by j=0,…,l positions. Applying T to a translate and then E^j gives Tu. Every translate therefore has output norm at least ‖Tu‖.

Restrict T to columns 0,…,h. For the complex exponential vector e(t) on these columns, of entries exp(ikt), let H(t)=‖Te(t)‖². Then H ≤ h+1 and its angular average is at most m by the sum of squared singular values. Summing the output energies over **all** integer translates with zero extension gives the angular average of |U(t)|²H(t) by expanding and integrating, where U is the Fourier polynomial of u. This bounds (l+1)‖Tu‖² from above. Replacing U by W for the full binomial changes that average by o((h+1)V), by Cauchy–Schwarz and the truncation bound.

Since |W|²=(1−4q(1−q)sin²(t/2))^n decreases on [0,π], the largest allowed average places height h+1 on |t| ≤ πm/(h+1) and zero elsewhere. Divide by (l+1)V. The prefactor (h+1)/(l+1) tends to one. With x=t√n, the normalized spectral density tends to a density proportional to exp(−q(1−q)x²), dominated after scaling by a Gaussian using sin(|t|/2) ≥ |t|/π. The limiting interval has radius πC/q. Its mass gives the claimed ceiling.

## Which frequencies survive the deadline?

A cascade with m internal coordinates and one port has rank at most m+1. Its scalar output series for the reversed weights is

$$Y(z)=(q+(1-q)z)^n\prod_j (z-α_j)/(1-\overline{α_j}z),$$

with poles of the denominator outside the disk, |αⱼ| < 1, and nonreal parameters paired by conjugation. Each factor has modulus one on the unit circle. The squared bias fraction retained by the final state is exactly the mass at k ≥ n of the probability distribution |[z^k]Y|²/V, because the last port is retained and all earlier port energies are lost.

For fixed L > 0 use αⱼ=(1−L/√n)exp(iuⱼ/√n) with bounded uⱼ, whose empirical distribution tends to ν. Let J have this output energy distribution. Then J/n converges in distribution to

$$1-q+G(X),\qquad G(x)=C\int \frac{2L}{L²+(x-u)²}\,dν(u),$$

where X has the Gaussian density above. To verify it, evaluate the angular mean of |Y|² at radius r=exp(−s/(2n)) and divide by V. This is E exp(−sJ/n). The driving polynomial contributes the previous Gaussian times exp(−s(1−q)). For each section its squared modulus at z=r exp(ix/√n) is

$$1-\frac{(1-r²)(1-|α_j|²)}{|1-\overline{α_j}z|²}.$$

The subtracted fraction is (s/√n)·2L/(L²+(x−uⱼ)²) + O(1/n) for fixed x,s and bounded uⱼ. Taking logs gives exp(−sG(x)) for the product in the limit. The driving Gaussian bound and section modulus at most one justify integration. Integer s already identifies convergence of exp(−J/n) by polynomial approximation on [0,1]. Thus the retained fraction squared tends to Pr(G(X) ≥ q) when the boundary has zero mass.

Choose an even number of sections, uⱼ at symmetric midpoints on [−B,B], with B < πC/q. As L decreases to zero after the large-n limit, G tends to πC/B inside the band and zero outside. At each fixed L it decreases strictly with |x| away from zero by integrating the kernel, so the boundary has zero mass. Taking B up to πC/q proves attainability to arbitrary precision. A diagonal sequence gives the limit. Reserve one rank for the port if needed.

## Why real settings alone fall short

For real αⱼ in (−1,1), take a subsequence on which the empirical distribution of Lⱼ=√n(1−αⱼ) converges on the compactified interval [0,∞]. For fixed x ≠ 0 the same scaled section loss converges to 2sL/(L²+x²) for Lⱼ tending to finite L and to zero for Lⱼ tending to infinity. In the latter case |1−αⱼz| is bounded below by a constant times 1−αⱼ for large n. These sequential limits give uniform approximation on the compactification at fixed x. The same calculation gives G(x) as C times the average of this kernel without s. It is strictly decreasing in |x| unless identically zero.

Each kernel is at most 1/|x|, so survival requires |x| ≤ C/q. Setting all Lⱼ=C/q reaches equality at both band edges and exceeds q inside after multiplying by C. This proves the real-section formula, including its optimality under mixing.

## Real gates for conjugate pairs

For α=ρ exp(iθ) put a=−ρ², c=2ρ cos θ/(1+ρ²). Use a real section with parameter a on the first stored coordinate and port, then a real section with parameter c on the second coordinate and the first section's **new stored value**. Feed the second section's port output back as next tick's first stored coordinate. Keep the first section's port output as the external output. This is an orthogonal update on three real coordinates. Eliminating the internal variables gives

$$\frac{z²−2ρ\cos θ\,z+ρ²}{1−2ρ\cos θ\,z+ρ²z²}.$$

Use the same Clifford embedding and sign-controlled input port as in the [single-section implementation](SQUARE_DELAY.md).

## Finite examples

For fair activity, finite tuning of the band radius B and width L gives these lower bounds on the **fraction of optimal bias**, before squaring. Parameters were chosen by a numerical grid search and rounded to denominator 2²⁴ before certification.

| n | m | Qubits | B | L | Certified fraction |
|---:|---:|---:|---:|---:|---:|
| 256 | 16 | 9 | 5.2 | 0.40 | 99.9320% |
| 1,024 | 32 | 17 | 5.6 | 0.28 | 99.9696% |
| 4,096 | 64 | 33 | 5.8 | 0.16 | 99.9862% |

Run `python3 -B -m models.square_spectrum`. The [integer check](square_spectrum.py) stores the two coordinates scaled by √(1−a²) and √((1−a²)(1−c²)). With integer denominator d each scale is at least 1/d. Rounding each stored value and port to within one integer unit injects norm at most 3d per pair update. Orthogonality permits summing these errors over all pairs and the first n ticks. The discarded norm upper bound is squared and divided by binom(2n,n) as in the single-section certificate. The [tests](test_square_spectrum.py) check conservation, the conjugate transfer polynomial, small rational comparisons, the three certificates and explicit two-qubit matrices for every input word through three later ticks. The limiting proofs are written mathematics and assume ideal operations.

[Fixed-reader tuning guarantees](SQUARE_TUNING.md) include a 27-qubit design and compare angle errors with global mixing.
