# A hard cap on simultaneous phase memory

Keep the [delayed question](LATE_QUERY.md) task with d fixed streams, m
rounds and sign answers and target fractions 0 < αⱼ < 1. Let W bound the number of reachable
states at each round boundary. Unless specified otherwise, impose **no
entropy efficiency assumption**. Each update sees only the old register
and a fresh angle. Natural sums of targets, rather than individual success
probabilities, control the exponents below.

* If k−1 < Σ αⱼ < k, the minimum possible W is Θ(m^(k/2)).
* At Σ αⱼ = k < d, the [maximum-score proof](INTEGER_WIDTH.md) gives
  Θ(m^((k+1)/2)). The earlier variance estimate is retained below.
* With the leading path budget, a positive limiting fraction of paths
  jointly active on k channels requires W/m^(k/2) → ∞.

These are state counts. A fixed-length binary register takes ceil(log₂ W)
bits. Constants may depend on the fixed targets and d.

## A fresh torus must fit into the next register

For query j, use the [backward decoder](PHASE_DECODER.md) zᵢⱼ at the end
of round i, rotating only by angles of stream j. Denote the state by Sᵢ.
The decoder modulus is at most one. Its initial real part is at least αⱼ.
At each step, the previous decoder equals the conditional mean of the next
one rotated backwards by the fresh angle. Thus E|zᵢⱼ| ≥ αⱼ. Write

    vᵢ = E Σⱼ |zᵢⱼ(Sᵢ)|²,       0 ≤ vᵢ ≤ d.

By conditional variance vᵢ₊₁ − vᵢ equals the expected squared Euclidean
distance from the old vector rotated by the d fresh angles to the new
decoder vector. In particular v is nondecreasing.

Condition on the old state. Let r be the k-th largest modulus. If r > 0
project onto k coordinates of modulus at least r. For a fixed candidate
next vector, being within distance u < r requires each fresh point on
its circle to land within u of one prescribed centre. Such an event has
probability at most u/r. Indeed, choose any point in that intersection.
All others lie within chord distance 2u of it, giving fraction at most
2 arcsin(u/r)/π ≤ u/r. Fresh coordinates are independent, so W candidates
cover probability at most W(u/r)^k. Set u = r/(2W)^(1/k). The resulting
bound, also trivial for r = 0, is

    vᵢ₊₁ − vᵢ ≥ E r² / [2(2W)^(2/k)].

Since Σ |zᵢⱼ| ≤ k−1 + (d−k+1)r, the mean radius is at least
β = (Σ αⱼ − k+1)/(d−k+1). For β > 0, Jensen and summation give

    W ≥ (1/2) [m β²/(2d)]^(k/2).

## Matching schedules away from integer totals

Use a grid of w = ceil(C√m) bins for a sufficiently large fixed C.
The attenuation q = sinc(π/w)^m tends to exp(−π²/(6C²)).
Choose C so this exceeds both max αⱼ and (Σ αⱼ)/k.
Allocate ceil(w αⱼ/q) consecutive active positions per channel along
one running list, taking positions modulo w. The total length is at most
kw for large m, and each individual interval is at most w. Therefore
no position activates more than k channels.

The first bin selects the mask. If stream one is active, initialise
its sum with that very bin. Otherwise discard the bin after selecting
the mask. No separate seed index survives the first update. All later
updates use only the mask and active modular sums.
The [same bin integration](LATE_QUERY.md) proves the targets. The state
count is at most 2^d w^k even between scalar updates. This proves the
upper bound. At integer total k this construction works with k+1 slots,
matching the stronger maximum-score lower bound.

## Earlier variance bound at the integer boundary

Suppose Σ αⱼ = k < d. Let s be the (k+1)-st largest modulus. Then

    |vᵢ − k| ≤ 2d E s.

For the upper side bound the largest k squares by one each and all
remaining squares by s. For the lower side the top k moduli sum to at
least k−(d−k)E s in expectation. Apply x² ≥ 2x−1 to those k entries.
Using the fresh-torus bound at rank k+1 gives

    vᵢ₊₁ − vᵢ ≥ (vᵢ−k)²/H,     H = 8d²(2W)^(2/(k+1)).

Put b = floor(m/4) ≥ 1. If v_b < k, the reciprocal 1/(k−vᵢ)
increases by at least 1/H on each earlier step. Thus v_b ≥ k−H/b.
If v_{m−b} > k, put x = vᵢ−k and y = vᵢ₊₁−k on the last b steps.
Then 1/x−1/y ≥ 1/(2H) since for y ≤ 2x one uses the increment
inequality, and for y > 2x the drop exceeds 1/(2x) ≥ 1/(2H).
Hence v_{m−b} ≤ k+2H/b. Both conclusions also hold in the opposite
sign cases by inspection.

The middle interval has at least m/2 steps but at most 3H/b variance
growth. Use the rank-k lower bound there with β = 1/(d−k+1) to obtain

    W ≥ (1/2) [m b β²/(96 d²)]^(k(k+1)/(4k+2)).

For two streams with fractions summing to one this gives exponent 2/3,
strictly above 1/2. The [maximum-score proof](INTEGER_WIDTH.md) improves this to one.

## Why the extra information criterion matters

With the leading path budget, joint activity of probability bounded below
on k specified streams has an early proxy T as in the late-query theorem.
The proxy is available by round o(m). For each selected stream its own
active event has terminal expected defect o(1) on that event, because
idle paths contribute at most 1/m in normalised gain and active mass
tends to the target. Restriction to joint activity can only decrease
this nonnegative integral. Replacing the joint event by T costs o(1)
since the defect is bounded by two. The martingale identity transfers
the expectation to every round after T is known. In particular the sum
of squared rotation errors on those k streams, weighted by T, has
expectation o(1) by the [variance identity](PHASE_DECODER.md). At each
later round all k moduli exceed 1/2 on a set inside T of probability
bounded below, uniformly in the round. Apply the conditional covering
argument there, projecting onto these k streams. The proxy is known
before every new rotation. Consequently m/(2W)^(2/k) → 0.

At two equal targets 0.4, the [minimum shared information](MASK_ENTROPY.md)
therefore requires W/m → ∞. A separated schedule can use O(√(m log m))
states under the same leading path budget. At m = 1000 the two earlier
111-bin schedules have identical scores. The shared schedule reaches
1 + 111² = 12,322 states and the separated one reaches 1 + 2×111 = 223.
These are example counts, not finite minima.

[Calculator](peak_width.py) and [tests](test_peak_width.py) check packed
schedules and state reachability. [Lean](PhaseParity.lean) verifies the
radius, quantisation and budget implications. The geometric, integer
boundary and asymptotic arguments are analytic.
