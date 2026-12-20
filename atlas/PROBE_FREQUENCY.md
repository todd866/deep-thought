# Less than two bits on average, unbounded fixed storage

Consider the [full-capacity detector](PROBE_RANK.md) at error 0.101 with
n preliminary readings and two final readings. Count each continuing
sign history once. There are 2ⁿ such histories. This is a uniform weighting
on histories, not a claim about the noise distribution.

**No shortlist of k final policies can cover more than 1 − 2⁻ᵏ of these
histories for 0 ≤ k ≤ n. A single detector attains all these bounds at once.**

Every subtree with k preliminary steps remaining is itself at capacity.
It needs at least k+1 policies. Thus every prefix of length n−k has at
least one continuation outside the shortlist. There are 2ⁿ⁻ᵏ prefixes.
The rolling block detector attains the bound by listing the most recently
introduced blocks first.

## Encoding the final choice

Ask whether the first policy is wanted. If so, send 1 and stop. Otherwise
send 0 and try the next. After n zeros the last policy is forced. For
three preliminary readings the optimal frequencies are 4, 2, 1, 1 out of
eight histories. The messages are 1, 01, 001, 000 respectively.

The total number of bits over all histories is 2^(n+1) − 2. Dividing by
2ⁿ gives **2 − 2^(1−n) bits per history**. At n = 20 that is approximately
1.999998 bits. A fixed field needs five bits. The longest message here
needs 20 bits. This is a cost for communicating the final policy to a
reader with the agreed codebook. It does not bound the detector's working
memory or the cost of collecting the measurements.

[ProbeFrequency.lean](ProbeFrequency.lean) verifies the universal miss
bound, simultaneous attainment with nested shortlists, and total question
count. Run `sh atlas/check-probe-frequency.sh`.

## Optimality over all binary prefix codes

Order any detector's used policies by increasing code length ℓⱼ. The
probability of needing a policy beyond the first k is at least 2⁻ᵏ for
k ≤ n. Expand the mean length as ℓ₁ plus the sum of successive length
increments weighted by the corresponding tail probabilities. Dropping
terms after k = n gives a lower bound equal to the mean of the first
n+1 lengths under weights p = (1/2, 1/4, …, 2⁻ⁿ, 2⁻ⁿ) for n ≥ 1.

For a prefix code, the first n+1 disjoint binary cylinders have total
weight ∑ 2^(−ℓⱼ) ≤ 1. Apply ln x ≤ x − 1 to x = 2^(−ℓⱼ)/pⱼ, multiply
by pⱼ and sum. This gives ∑ pⱼ ℓⱼ ≥ ∑ pⱼ log₂(1/pⱼ). The displayed
message scheme attains equality because its lengths satisfy 2^(−ℓⱼ) = pⱼ.
The n = 0 case requires an empty message. The following formal proof uses a discrete inequality in place of logarithms.

## Lean verification of the exact optimum

[ProbePrefix.lean](ProbePrefix.lean) represents messages as lists of
Booleans. Each policy gets one message, and a message cannot be a prefix
of another policy's message. The codebook is shared in advance.

* `kraft` splits the codebook by the first bit and bounds its total binary
  cylinder weight by one.
* `residual` removes shortest words in turn, using the history count that
  remains uncovered and the elementary inequality j+1 ≤ ℓ + 2^(j−ℓ)
  for integer lengths. The calculation avoids rounding and logarithms.
* `converse` proves that every successful full-capacity tree and every
  binary prefix code for its final policies spend at least 2^(n+1) − 2
  bits in total across all continuing histories.
* `attained` constructs a tree and actual prefix-free words achieving
  equality, including at n = 0.

Run `sh atlas/check-probe-prefix.sh` to check the proofs and axiom audit.
This is a single-policy message with exact recovery. Coding many runs
together, transmitting only an action, and nonuniform histories are
separate questions.
