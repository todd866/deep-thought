# How much error still forces a return?

Use the [weighted selector](SELECTOR_RING.md) with at most 2ᵗ states,
t ≥ 1. The deterministic update preserves each state's weight. The
target activation probability p lies strictly between zero and one.
Write Q(r) for the probability of a binary history r under independent
choices, and H(r) for its actual probability.

**If every relative error |H(r)/Q(r) − 1| is at most δ and δ < |1−2p|,
then exactly 2ᵗ states are needed and every state returns after t steps.**
Shorter periods dividing t are possible. This forces the transition rule
to rotate histories, while the weights may differ from Q.

[Lean](SelectorTolerance.lean) proves decoding, repeatRead and repeatState.
Every history has positive mass, so it labels exactly one state. Adjacent
histories have equal actual weight. If the appended bit differs from the
dropped bit, their target weights u and v satisfy
|u−v|/(u+v) = |1−2p|. The relative error intervals cannot overlap.
Thus the outgoing bit must return and the history rotates.

## From visible probabilities

Under the independent idle-probe model let V and V₀ denote actual and
target visible probability laws. For a proposed hidden history r multiply
the [signed probes](SELECTOR_HISTORY.md) to obtain S(r,y). Lean proves
the exact identity H(r) − Q(r) = ∑ᵧ (V(y) − V₀(y)) S(r,y), accounting
for the common 2ᵗ scaling of law. The theorem observedReturn gives a
sufficient test using only the visible law and the known target. Require

    ∑ᵧ |V(y) − V₀(y)| |S(r,y)| ≤ δ Q(r)   for every r.

This test can be conservative. The sharp threshold below concerns the
recovered relative errors. It is not a tolerance on raw frequency errors.
For sampled data one would need simultaneous uncertainty bounds. Rare
histories and scores as large as 2ᵗ can demand substantial sample sizes.

## Why strict inequality matters (paper derivation)

For t ≥ 2 label the rarer bit 1, with probability p < 1/2, q = 1−p
and g = q−p. Rotate binary words except when the suffix of length t−1
is all ones. On that suffix append the complement of the dropped bit.
This swaps two successors, merging the all-ones fixed point and the
single-zero orbit into one cycle of length t+1.

Give every state in the merged cycle mass 2q pᵗ. Relative to Q the
all-ones word gains fraction g and each single-zero word loses fraction
g. Put A = pᵗ and B = t q p^(t−1). Redistribute the missing mass
g(B−A) proportionally over the remaining words. Their relative gain
is at most g since 2B ≤ 1. Indeed B increases up to p = 1/2 on this
interval and t/2ᵗ ≤ 1/2. All weights are positive and stationary.
Thus equality really can admit a longer cycle for every such t and p.

For p = 1/3, t = 2, fix 00 with mass 5/9 and cycle 01 → 11 → 10 → 01,
each of mass 4/27. The maximum relative error is exactly 1/3.

Run atlas/check-selector-tolerance.sh and python3 -B -m unittest
atlas.test_selector_tolerance. [Exact tests](test_selector_tolerance.py)
check the construction for t = 2 through 9 at three biases and evaluate
the visible certificate on two perturbed distributions.
