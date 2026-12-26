# How much extra memory reliability can escape observation?

In the [shared fault model](SHARED_FAULT.md), match all cell fault laws
through order d ≥ 1 with 49% marginal error. Require A to fail the
balanced history task at every finite panel size. Require B to have
channel contrast at least 1/3 + 2^(−k) on n cells, for an integer k ≥ 1.
Contrast means the largest total variation distance between two output
laws before calibration. The extra contrast is available to spare.
It does not measure robustness to arbitrary changes of the model.

**The least such n, optimised over pairs, is Θ(max(d, d⁴/k³))**
with absolute constants uniform in d and k.

So even if A only just fails, any fixed positive safety margin on B
costs fourth-power growth. Linear panels can only give exponentially
small spare contrast, and some achieve it. A polynomially small margin
such as 1/d gives order d⁴/(log d)³ for d ≥ 2. This extends the
[boundary result](FAULT_EDGE.md) and places the margin on the successful
side, unlike the [earlier fourth-power bound](FAULT_ORDER.md).

## Upper bound on what a small panel can hide

From the boundary result, A puts at least 2/3 at zero bias and n > 2d.
Suppose d ≥ 2k. Set L = floor(d/(2k)) ≥ d/(4k). We show that
n ≤ kL⁴/8 is impossible. For the Chebyshev polynomial T_L define

    b = 1 + 1/L²,
    K(z) = [T_L(b−2z)/T_L(b)]^(2k).

This polynomial has degree at most d, is nonnegative and equals one at
zero. Its expectation on B equals that on A, hence is at least 2/3.
For z ≥ 1/(2L²) in [0,1] the numerator has modulus at most one.
The denominator is at least two since T_L(1) = 1, T'_L(1) = L²
(from the cosine formula) and T_L is convex above one by its product
over real roots below one. Thus K ≤ 4^(−k) there.

For smaller z write x = kL²z. In the product over roots all ratios
are in [0,1]. The largest root c = cos(π/(2L)) satisfies
b−c ≤ (1+π²/8)/L² < 3/L². Its factor alone gives

    K ≤ (1−2z/(b−c))^(2k) ≤ exp(−4x/3) ≤ exp(−x).

Let D be the conditional contrast at z. The affinity argument in the
earlier bound gives D ≤ √(1−(1−z²)^n) ≤ √n z. If x ≤ 1 this is at
most x/2, and exp(−x) ≤ 1/(1+x) ≤ 1−x/2. If x ≥ 1 then

    1−D ≥ (1−z²)^n/2 ≥ exp(−2nz²)/2 ≥ exp(−x).

Indeed z ≤ 1/2, log(1−z²) ≥ −2z², and 2nz² ≤ x/8. Also
exp(7/8) ≥ (1+7/16)² > 2. Thus D+K ≤ 1 throughout the inner interval.
Everywhere D+K ≤ 1+4^(−k). Averaging bounds B's contrast by
1/3 + 4^(−k), strictly below the target. This gives n > d⁴/(2048 k³).
When d < 2k the linear lower bound already suffices.

## Matching examples with a tunable gap

For k ≥ 17 put r = min(d, floor(k/17)). Interpolate on zero and

    zⱼ = (r²+j²)/(20d²),   j = 0,…,d.

Normalise reciprocal products of node differences to weight +1 at
zero as in the boundary construction. The signs at zⱼ alternate
starting negative. Cancelling factors gives absolute weights

    W₀ = ∏ᵢ₌₁ᵈ (1+r²/i²),
    Wⱼ = W₀ · 2r²/(r²+j²) · (d!)²/((d−j)!(d+j)!)   for j ≥ 1.

For i ≤ r the product is bounded by binom(2r,r)² ≤ 16^r via
1+t² ≤ (1+t)². The rest is at most exp(r) by summing r²/i²
with the integral test. Hence W₀ ≤ 64^r. The factorial ratio is
at most one. Splitting the sum at r gives Σ Wⱼ ≤ (1+4r)W₀ ≤ 512^r.

Put a = 1/(100·512^r). Give A mass 2/3 at zero and B mass 2/3−a.
Assign aWⱼ to A at odd j and to B at even j. Their difference annihilates
degrees through d by interpolation. The same common anchor as in
[the boundary proof](FAULT_EDGE.md) fixes the marginal, since the
added positive mass in A is at most 1/100 at biases ≤ 1/10.
A fails forever. Every positive bias in B is at least r²/(20d²).

Take n = ceil(16000 d⁴/r³). Each positive regime has majority error
at most exp(−nz²/2) ≤ exp(−20r) ≤ 2^(−20r) ≤ a/4 by affinity.
Thus B achieves at least 1/3+a/2 ≥ 1/3+2^(−k), since k ≥ 17r.
As r ≥ min(d,k/34), this gives the stated order. For 1 ≤ k < 17
use the [earlier pair](FAULT_ORDER.md) with n = 16·201²d⁴.
Chebyshev's inequality gives error ≤ 1/16 on B, hence contrast ≥ 7/8.
The finite range of k changes only the absolute constant.

## Checks and scope

[Lean](FaultMargin.lean) verifies the two inner inequalities, the
finite weighted bound and the success inequality. [Audit](check-fault-margin.sh).
The polynomial construction, probability reductions, interpolation and
asymptotics are paper proofs. [Rational witnesses](fault_margin.py)
implement the k ≥ 17 construction. [Tests](test_fault_margin.py) cover
all 120 pairs (d,r) through d = 15 and selected certificates through
d = 100. This is a model-specific resource law. No claim of priority
or of a universal physical memory cost is implied.

[Observation time](FAULT_TIME.md) measures how many independent ticks reveal the first difference.
