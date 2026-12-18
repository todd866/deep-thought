# How much must the running register forget?

Use the [one-pass cosine experiment](STREAM_READER.md) with n ≥ 3,
arbitrary finite state spaces and a deterministic blank start. Each step
has access to the current angle and old register only. The last register
determines the output sign, read for free. Measure all entropies under the
uniform input mixture. For target contrast 0 < δ < A = 2/π, define

    m = n−1,   a = π²/6,   α = δ/A,
    R = [ln(am) + ln ln(am) + 1]/2.

Three costs in bits are ordered for every controller.

    H(S₁,...,Sₘ)/m ≤ maxᵢ H(Sᵢ) ≤ Σᵢ H(Sᵢ₋₁ | Sᵢ,θᵢ) + H(Sₙ).

The first counts the entropy rate of the register path, not the input
transcript. The last includes a final reset with no side information.
The first inequality is subadditivity. For the second, each update loss
plus H(new) − H(old) equals I(new; current angle) by independence and
determinism. These nonnegative adjusted charges telescope to the total
and their partial sums dominate the current state entropy.

**Result.** All three costs are at least (α − exp(−am)) R / ln 2.
For fixed δ the minimum path entropy rate is α R / ln 2 + o(1).
The minimum peak entropy and minimum reset-inclusive charge each lie
between α R / ln 2 − o(1) and α R / ln 2 + h₂(α) + o(1).
Thus all three have the same growing terms, including the log-log term.
The additive gap for the last two is at most one bit asymptotically.

## Lower bound from a single path

Fix a positive-probability register path through the first m angles.
At step i the transition used occupies fraction pᵢ of the circle. The path
event is a rectangle of mass ∏ pᵢ. Its self-information per step in nats is
h = −Σ ln(pᵢ)/m. Given the path, the first m angles are independent on
their respective sets and the last angle remains fresh. Their first
harmonic magnitudes are bounded by sinc(πpᵢ). Integrating the last sign
costs a factor A. By the [sinc estimate](JOINT_READER.md) and AM–GM,

    α ≤ E ∏ sinc(πpᵢ) ≤ E q(h),     q(h) = exp(−am exp(−2h)).

For all h ≥ 0, R q(h) ≤ h + R exp(−am). To see this, set
h₀ = ln(am)/2 and x = am exp(−2h). For h ≥ h₀,

    h x ≥ exp(2(R−h))/(2 exp(1)) ≥ R−h.

The last inequality is the exponential tangent at one. Hence
R q(h) ≤ h(1+x) exp(−x) ≤ h. On [0,h₀] the second derivative
4x(x−1)q(h) is nonnegative. The chord from zero to h₀ proves the
remaining case. Taking expectations gives the lower bound.

## Upper bound from a gated cyclic sum

Choose W even by rounding √(am ln(am)) upward to an even integer.
Increase it if necessary until C = A sinc(π/W)^m ≥ δ. This increase
is unnecessary for sufficiently large n. Activate on k = ceil(Wδ/C)
of the first W equal bins. Store the bin index there and a single idle
state elsewhere. Add subsequent bin indices modulo W on active states
only, using the even-width final grid in the streaming note. On idle
states give a constant sign. The active decision has contrast C for
each fixed first index because the other angles are fresh and first-bin
rounding error is independent of its index. Total contrast is p C ≥ δ
for p = k/W.

The first state has entropy h₂(p)+p log₂ k. After the next angle the
active register is uniform and all later updates preserve that law.
Every update discards zero conditional bits since the initial state is
blank and each subsequent update is a permutation given the angle.
Consequently the peak and final charge are h₂(p)+p log₂ W. The path
entropy rate is p log₂ W + O(1/m) since later transitions contribute
p log₂ W each.

Writing l = ln(am), Taylor expansion gives C/A = 1−1/l+O(1/l²)
and ln W = (l+ln l)/2 + o(1). Hence p ln W = α R + o(1), proving
the claims. Activation is deterministic. No independent seed is needed.

## Finite check

At n = 64 and δ = 0.602879 the lower bound is 4.90185 bits. Using all
44 active bins gives 5.45944 bits or less. These are Shannon quantities.
A fixed binary register still needs six bits. This example uses the pure
cosine signal, separate from the two-harmonic communication example.
Sensor cost, saved outputs, repeated access and hardware dissipation are
outside this accounting.

[Lean](PhaseParity.lean) checks the algebraic steps on both branches given
the tangent and chord inequalities. The information theory, calculus and
asymptotics are analytic. [Tests](test_stream_cost.py) check the supporting
line and integrate small gated protocols against the raw reset ledger.
[Bounds calculator](stream_cost.py)

[Persistent class theorem](PERSISTENT_FLAG.md) closes the remaining additive gap for fixed contrast.
