# Permanent writes without a preferred direction

A walker swaps one bit with each edge it crosses. The walker can turn
back, and the complete machine can undo every step. Yet on an infinite
tree with three neighbours per vertex, **one quarter of the steps cross
an edge exactly once in the entire two-sided history**. On each of those
edges an incoming bit stays in place forever. Viewed in reverse, the
same step stores the old bit forever in the other direction.

No edge needs to start empty. No step is designated the first. What
the geometry explains here is persistence. It leaves the preference
between orientations unresolved.

## A mechanism stated as a local relation

Give each vertex one incident edge of each of q colours, q = b+1.
Every edge has one lamp bit. The walker has a register bit a and a
two-sided tape of pairs (colour, bit). Along the selected edge, let
x be the incoming bit and y the old lamp. The local constraint is

    new lamp = x,    outgoing bit = y,    a′ XOR a = x AND y.

Cross the edge and advance the tape, leaving the outgoing pair on its
spent side. Exchanging the ends of the crossing preserves all three
relations. Reflecting tape positions by i ↦ −1−i conjugates the step
to its inverse. Reversing the tape supplies exactly the old lamp as
input. The register computes the parity of the bitwise intersections
of the incoming and outgoing streams, relative to its initial value.

This is a testable dependence within the model. Hold all other inputs
and the route fixed. Change x at a crossing that is never revisited.
All later states differ in the lamp at that edge. If y was one, the
intervention also changes every subsequent register value, since all
later gate inputs are identical. The computation uses a former lamp
value even as the machine replaces it. This gate alone is a small
reversible computation. It does not establish universal computation.

## The supply of untouched edges

For probabilities, take the colours independently and uniformly along
the whole tape. The tape is part of the initial state. Condition on any
realised route when reasoning about the payloads. Independent fair
payloads, lamp bits and register give a uniform law on those variables
under each local permutation. Blank memory is unnecessary. The swap
transfers a value and preserves the displaced one. An observer still
needs an address and a reference for what the value represents.

Readdress the current departure vertex as the empty word. A step of
colour c removes the top letter if it equals c, and adds c otherwise.
Away from the empty word the walker has one inward choice and b outward choices.
Let S(n,d) be the probability of avoiding the empty word through n
more moves starting d edges away. For d ≥ 1,

    S(0,d) = 1,    S(n,0) = 0,
    S(n+1,d) = [S(n,d−1) + b S(n,d+1)] / (b+1).

For b ≥ 1 the limit is e(d) = 1−b^(−d). For b > 1 the error is bounded
by c^d λ^n where c = 2/(b+1) and λ = (1+bc²)/((b+1)c) < 1.
At b = 1 the limiting function is bounded, harmonic and zero at zero.
It must vanish everywhere. In particular the line has no permanent
last crossing of a specified traversed edge, almost surely.

Immediately after crossing an edge its far endpoint is one step from
the departure vertex. No return to that vertex means no recrossing.
The two events are equivalent because deleting the edge separates the
tree. The probability of no recrossing is e(1). The analogous backward
question uses disjoint tape colours. Conditional on the central colour,
the two probabilities agree and multiply.

| Neighbours q | Last crossing in the chosen direction | Only crossing in either direction |
|---:|---:|---:|
| 2 | 0 | 0 |
| 3 | 1/2 | 1/4 |
| 4 | 2/3 | 4/9 |
| 5 | 3/4 | 9/16 |

These probabilities are also almost-sure frequencies. The indicator of
a single crossing is a shift-equivariant function of the two-sided
independent colours, so the ergodic theorem applies. Equivalently,
truncate each test at h moves on either side. The error probability is
at most 2λ^h and windows more than 2h apart are independent. Taking
h = floor((j−1)/3) bounds the absolute covariance at lag j by 8λ^h.
Thus the variance of the count in N steps is O(N). Chebyshev and
Borel–Cantelli along the squares give convergence of the frequency,
and monotonicity of counts fills the gaps between squares.

For b ≥ 2 the ordered cuts have no first element. A selector that uses the colour
history alone to label one end as the future, agrees at every shift of
the observer, and changes sign under reversal cannot exist almost surely.
Shift invariance would make the sign almost surely constant by ergodicity.
Reversal preserves the colour law and would give both signs equal mass.

The frequency statement is stationary for the increments and for the
view from the moving walker. There is no uniform probability law on
absolute positions on this infinite tree. [The stationary switch
obstruction](KNOT_REGISTER.md) concerns a fixed observable under a
stationary probability law. Here the edge is chosen at the crossing.
Holding it fixed thereafter changes the frame of observation.

## When may the observer trust an entire archive?

Anchor a reader at an arbitrary visited vertex. This is an extra
choice for decoding. At depth m the unique simple route back to that
vertex names m lamps. Each holds the input from the latest outward
crossing of its edge since the observer started. The positions form
a stack. They retain selected input values, without retaining every
input or identifying their original times.

For a prefix ending at depth j, let the walker now be k edges farther
along that route. Some part of the prefix is touched again exactly
when the walk returns to depth j−1. Conditional on the history through
this observation the risk is b^−(k+1), independent of j. This counts
a rewrite even if the new bit equals the old bit. Stopping on past
data is allowed, advance knowledge of the unused colours is excluded.
At any finite separation a future return remains possible.

For b ≥ 2, release entry j at the first visit to depth j+kⱼ, using
a deterministic nondecreasing sequence of nonnegative integer margins.
Every finite depth is reached almost surely. For example, from any
smaller depth a run of sufficiently many outward steps has a uniformly
positive chance, and repeated attempts exhaust the failure probability.
Delaying a release until this deadline is optimal among rules required
to release by that depth, when success means never retouching the
released path. Any earlier successful release must still name the same
untouched prefix at the deadline.

Set ρ = 1/b and rⱼ = ρ^(kⱼ+1). The probability that **none** of the
first N releases is ever retouched is

    A_N = (1−r₁) ∏_{j=2}^N (1−rⱼ)/(1−ρ rⱼ).

The individual failures overlap. To derive the product, split the walk
at successive release depths. From release j until release j+1,
success requires hitting height kⱼ₊₁+2 before zero, starting at kⱼ+1
relative to the forbidden depth j−1. Its probability is
e(kⱼ+1)/e(kⱼ₊₁+2). The unused independent colours at each first
arrival supply the next block. After release N the final factor is
e(k_N+1). Rearranging gives A_N.

On a three-way tree with ten extra edges this becomes
(2047/2048)(4094/4095)^(N−1). One entry has 99.95% survival probability.
All 10,000 survive together with about 8.7% probability.

## Exact threshold for indefinite retention

The events of success through N decrease with N. Since 0 ≤ rⱼ ≤ 1/2,

    −2 ∑ rⱼ ≤ log A_N ≤ −(1/2) ∑ rⱼ

with both sums through N. Therefore **positive probability of no
retractions forever is equivalent to convergence of ∑ b^(−kⱼ)**.

* The ceiling of log base b of j is insufficient. Any fixed multiple
  strictly above one, rounded up, suffices.
* With a finite total risk, only finitely many entries are ever
  retouched almost surely. For divergent risk even the event of no
  retractions from any fixed index onward has probability zero, by
  the same product starting there. A countable union gives infinitely
  many retractions almost surely.
* A direct reliability budget is kⱼ = ceil(log base b of
  j(j+1)/δ)−1 for 0 < δ < 1. The risks sum to at most δ by telescoping.
  With probability at least 1−δ the entire infinite archive survives.

This still assumes neighbouring steps and a rule for composing them.
The observer introduces an anchor and an orientation for its releases.
The geometry creates opportunities for durable records in either
orientation. It does not account for a cosmological preference.

## Evidence and scope

Tree transience and lamp stabilisation have a substantial literature,
including [Karlsson and Woess](https://arxiv.org/abs/math/0606046) and
[Gilch](https://arxiv.org/abs/0708.3766). No priority claim is made.

* [CutMachine.lean](CutMachine.lean) verifies the reversible machine,
  tape, permanent write given a no-return path, and parity computation.
* [CutSurvival.lean](CutSurvival.lean) reduces the colour average to
  the radial recurrence, proves its limit including the line, the
  two-sided product limit and the finite upper-boundary hitting law.
* [CutArchive.lean](CutArchive.lean) proves the product rearrangement,
  log bounds and summability criterion for the specified factors.
* [Machine tests](test_cut_machine.py) enumerate colours, reverse
  payload histories and check the register. [Archive tests](test_cut_archive.py)
  independently solve the hitting equations and check deadlines.

The probability-space interpretation, independence at first arrivals,
almost-sure frequencies, orientation obstruction and pathwise optimality
are paper arguments. The release product in Lean uses zero-based indices.
Run the three atlas/check-cut-*.sh scripts and
`sh atlas/check-tests.sh -p 'test_cut_*.py'`.
