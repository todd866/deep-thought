# How much can early stopping save?

Use the [local binary protocol](JOINT_READER.md) on n angles, with equal
prior odds of densities 1 ± f(u) where u is their sum modulo 2π. Here f
is any fixed measurable mean-zero function with |f| ≤ 1 and A = E|f| > 0.
Expectation without a subscript uses the prior mixture, which is uniform.
A decision g ∈ {−1,1} has contrast E[fg], twice success probability minus
one. A joint sensor attains A.

For any fixed target 0 < δ < A, put T = (n/2) log₂ n. Then

    minimum expected binary queries / T → δ/A,
    minimum transcript entropy in bits / T → δ/A.

Minima here mean infima over protocols reaching δ. The tree can revisit
coordinates and choose arbitrary measurable binary tests from past replies.
It must stop almost surely. There is no additional timing channel. With an
independent random seed, condition transcript entropy on the seed. This
is a limit for the raw answer transcript, not for the single output bit.

## Why most of the work cannot be compressed away

Fix the seed. Each leaf of positive probability is a rectangle with volume
v. For any nonzero integer k, the [harmonic estimate](JOINT_READER.md)
gives

    |E[exp(iku) | leaf]| ≤ exp(−π² n v^(2/n)/6).

Let v₀ = (log₂(n)/n)^(n/2). On leaves with v ≥ v₀ the right side goes
uniformly to zero. For any fixed trigonometric polynomial this controls
the conditional average minus its constant term. Approximate f and |f|
in circle L¹ by such polynomials. The sum over these leaves of absolute
integrated approximation errors is at most the global L¹ error since u is
uniform and the rectangles are disjoint. Thus on this collection the
total signed gain is o(1) even with leaf-specific signs, while the total
available joint contrast is A times its mass plus o(1). The errors are
uniform in the tree. No pointwise approximation of an arbitrary f on a
shrinking rectangle is required.

Consequently the remaining leaves must have mass at least δ/A − o(1).
Each contributes at least log₂(1/v₀) = T − (n/2) log₂ log₂ n bits of
self-information when visited. Summing proves the entropy lower bound.
The binary prefix condition bounds expected length below by entropy.
Equivalently, leaves at depth below (1−ε)T have o(1) gain for any fixed
ε > 0, since those with v < v₀ have combined mass at most 2^((1−ε)T)v₀.
At least δ/A − o(1) probability must therefore reach that depth.
All inequalities average over independent seeds.

## A deterministic protocol attaining the fraction

Use M equal bins per coordinate, rounding √n log₂ n up to a power of two.
The sum of the bin centres differs from the actual unwrapped sum by a
mean-zero error of variance nπ²/(3M²) under Haar. For a fixed continuous
trigonometric approximation p to f, report the sign of p at the estimated
sum. Loss relative to A is at most twice the L¹ approximation error plus
twice the expected change in p, which tends to zero by uniform continuity.
Taking the best sign on each bin rectangle therefore gives contrast Cₙ → A.

First ask whether angle one lies in an arc of normalised length δ/Cₙ,
for n large enough. On rejection give a constant answer. This branch
has zero gain since the other angles make the sum uniform. On acceptance
run the full bin protocol. Averaging over rotations of the arc gives
gain δ, so a deterministic orientation attains at least δ. Expected depth
is 1 + (δ/Cₙ)n log₂ M, proving both upper bounds. Private randomness is
unnecessary.

## Finite check for the two-harmonic signal

For the earlier f, A = 0.9 × 7/(3π). On leaves with v ≥ (s/n)^(n/2)
the unused contrast per unit mass is at least A−η where

    η = (1.125 + 5.4/π − A) exp(−π²s/6).

The absolute Fourier coefficient sum of f is 1.125. For |f| use
0.9 |cos u| (3−cos² u)/2. The coefficient sum in absolute value of
|cos u| is 4/π, by integrating its cosine series (the nonconstant sum
is (4/π) Σ_{j≥1} 1/(4j²−1) = 2/π). The second factor without 0.9
has absolute sum 1.5. Multiply these bounds and subtract the known
constant A. Hence for η < δ and 0 < s < n both costs are at least

    (n/2) log₂(n/s) (δ−η)/(A−η).

At n = 64 and δ = 0.602879, s = 1.29 gives over 151.26 bits.
The six-bit bin protocol with an activation query costs under 358.55
on average. The asymptotic fraction is about 90.19% at this target.
These numbers bound the finite optimum without identifying it.

[Lean](PhaseParity.lean) checks finite aggregation, cost transfer and the
activation identity. The Fourier and asymptotic arguments are analytic.
[Tests](test_variable_reader.py) integrate a stopped tree and compare
activation arcs and [finite bounds](variable_reader.py).

[Streaming memory](STREAM_READER.md) gives an exact width law and separates full transcript entropy from live register size.
