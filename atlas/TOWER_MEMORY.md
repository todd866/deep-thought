# Zero entropy rate and unbounded predictive memory

Use the [phase tower](PHASE_TOWER.md) at stationary frame boundaries, with
uniform counter residues, independent uniform angles and constant payload.
Let X and Y be the previous and next n complete frames. Let S be any finite
state making X and Y conditionally independent. This includes stochastic
generators with a hidden Markov state at the cut, even if a different
generator is fitted for each n.

| Frames on each side | Certified lower bound on states | Fixed-width bits required at least |
| ---: | ---: | ---: |
| 256 | 3,490,136 | 22 |
| 1,024 | 34,356,734,054 | 35 |
| 4,096 | 205,177,519,376,562 | 48 |

The state count grows faster than every fixed power of n. This strengthens
the [support count](TOWER_COUNT.md), which alone cannot rule out generating
many words with a small randomised machine. These are exact-law bounds,
not a limit on approximate prediction or on program description length.

## A test for shared memory

Call a pair legal if it occurs with positive joint probability. Let π be
the probability of a legal pair after sampling X and Y independently
from their marginal laws. Under the true joint law legality is certain.

Draw two independent copies of the proposed model. Whenever their hidden
states agree, joining the first past to the second future is legal almost
surely, by conditional independence. Hence

    π ≥ Σₛ Pr(S=s)² ≥ 1/|S|.

Also I(X;Y) ≥ −log₂ π. Indeed restricting the product law to the legal
set and normalising leaves a nonnegative relative entropy term in addition
to −log₂ π. The result therefore measures actual shared information too.

## What an independent join must preserve

Take n = 2ᵏ. Tags in either block determine its starting residue modulo
2^(k−1). For length at least four a tag one identifies the even-index
subsequence, whose tags can be complemented to repeat the argument after
halving. Stop at length two. Consecutive blocks have the same residue
since n is divisible by that modulus. Independent samples agree with
probability 2^(1−k).

This alignment identifies every level i from 0 to k−2. Each block contains
m = 2^(k−1−i) visits to level i. At the joining angle, past wraps partition
the circle at jαᵢ modulo one for 0 ≤ j ≤ m. Future wraps partition it at
−jαᵢ. This follows by summing the wraps backwards and forwards. Endpoints
have zero mass. Let gᵢ(m) be the largest gap between adjacent cuts in
either partition, including the wrap to zero.

The two independently selected cells must overlap. Splitting at zero,
one left endpoint must lie in the other cell. Conditional on the first
cell, the probability the second contains its left endpoint is at most
gᵢ(m), and conversely. Counter conditioning leaves the angles independent
and uniform across levels. Ignoring deeper levels can only increase the
bound. Thus

    π ≤ 2^(1−k) ∏_{i=0}^{k−2} min(1, 2gᵢ(2^(k−1−i))).

[Calculator](tower_memory.py) orders cuts using normalised integer powers
of each prime rounded down on a 64-bit fractional grid. Even tied grid
points are safe. For successive rounded values x,y, the true ratio is
at most (y+1)/x. Use log₂(1+t) ≤ 2t and round the resulting upper bound
upwards. The table uses rational products and integer ceilings.

## Why the growth is superpolynomial

For α the fractional part of log₂ p and m ≥ 2, pigeonhole m+1 multiples
into m equal intervals. Reduce the resulting approximation to a/q with
q ≤ m and |qα−a| ≤ 1/m. The first q points lie within 1/m of a complete
q-grid, so g(m) ≤ 1/q + 2/m.

Writing u = a+q floor(log₂ p), the distinct integers p^q and 2^u differ
by at least one (u ≥ 0). Their ratio in either direction is at most
2^(1/m) ≤ 1+1/m by convexity. Thus p^q ≥ m and q ≥ log₂(m)/log₂(p).

The first k odd primes have log size O(log k). For completeness the central
binomial coefficient lies between 4^t/(2t+1) and (2t)^πₚ(2t), where πₚ
counts primes. Each prime contributes at most 2t because each prime power
in the factorial valuation difference contributes at most one to the
exponent. Taking t = k² gives more than k+1 primes for large k.

For the first floor(k/2) levels, m ≥ 2^(k/2), hence every gap bound there
is O(log k/k). Multiplying proves −log₂ π = Ω(k log k). For general n,
restrict both blocks to the largest adjacent dyadic subblocks at the cut.
Thus shared information is at least of order log n log log n, while the
support count bounds it above by order (log n)². The exact asymptotic
order remains open here.

[Lean](TowerMemory.lean) checks the collision inequality, state implication,
endpoint and averaging steps and logarithm bound. [Audit](check-tower-memory.sh).
[Tests](test_tower_memory.py) check tag recovery, independent numerical
interval intersections and the integer certificates. The probabilistic,
information-theoretic and asymptotic deductions are on paper.

[Approximate reproduction](TOWER_TOLERANCE.md) extends the lower bound to any fixed joint total variation error below one.
