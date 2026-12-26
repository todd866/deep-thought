# Three well-spaced readings can witness every detectable direction

Start a finite n-state Markov chain in a stationary distribution.
A light signals exactly two states. If **any** binary movie has a
different probability from its reverse, there are positive gaps i < j
with j ≤ n−2 such that the probabilities of light at three times differ.

    P(on at 0, i, i+j) ≠ P(on at 0, j, i+j)

Both comparisons fit within 2n−4 frames counting the two endpoints.
One marked state [always hides direction](KNOT_ARROW.md). Here three
readings suffice to witness a difference in the law. Individual trials
can still give very little evidence. Testing all candidate pairs can
require many runs. No claim of priority is made. Related work by
[Yong Chen](https://arxiv.org/abs/1101.5482) treats three hidden states
with more general observations.

## Why three?

Let D project onto the lit coordinates. In that plane choose the lit
indicator u and a contrast v of stationary mean zero. If the light has
zero probability there is no directional record. Otherwise take the
coefficient of u to be the stationary mean conditional on light. Let
B(d) be the two-by-two matrix of D P^d on the plane. The upper left
entry of B(d₁)…B(dₖ) is the chance of the k further lights conditioned
on the first light, with intervening frames unrestricted.

The two orders of a pair of gaps agree exactly when

    B(i)₀₁ B(j)₁₀ = B(j)₀₁ B(i)₁₀.

For a window of span W impose this only when i+j ≤ W. If A is a
product of span s ≤ W and C the product in reverse order, then
A₀₀ = C₀₀ and B(i)₀₁ A₁₀ = C₀₁ B(i)₁₀ whenever i+s ≤ W.
Both identities follow by induction, prepending a factor to A and
appending the same factor to C. This includes vanishing entries.
Expanding every dark observation as one minus the lit indicator
therefore gives symmetry for every film within the window.

The two off-diagonal entries both come from powers of the same
operator on the n−1 dimensional space of centred functions. Subtract
the mean from u before propagation, since its constant part has zero
contrast. Cayley–Hamilton reduces each power to the same linear
combination of powers 0 through n−2 for both entries. At zero the
off-diagonal entries vanish. Checking positive distinct gaps through
n−2 thus settles all windows at once.

## Why the bound is sharp

For each n ≥ 4 set m = n−3 and use uniform stationary weights. Let
u indicate the first two states, a = nu − 2·1, b = e₀ − e₁ and
c₁,…,cₘ an orthogonal basis of contrasts on the remaining states.
On these column functions let N kill constants. For m ≥ 2 set

    Na = c₁,   Nb = c₂,   Ncᵢ = cᵢ₊₁ for i < m,   Ncₘ = a + b.

At m = 1 use Na = c₁, Nc₁ = b, Nb = a. Adding εN to the uniform
averaging matrix gives a strictly positive doubly stochastic P for
small positive ε. The first passage from b to a takes m powers, and
from a to b takes m+1. Before m both cross terms vanish. Hence every
pair of distinct gaps of total span below 2m+1 passes the test above.
At gaps (m,m+1) the excess over the reverse probability is exactly

    2(n−2) ε^(2n−5) / n².

Indeed the middle projection is (u uᵀ + b bᵀ)/2. Its u term is symmetric.
For the b term the first nonzero contractions are uᵀP^m b = 2(n−2)ε^m
and bᵀP^(m+1)u = 2ε^(m+1)/n. This gives the first witness at 2n−4
frames. With seven states the first comparison is frames (1,5,10)
against (1,6,10).

## Checks

- [TwoMarkArrow.lean](TwoMarkArrow.lean) proves the product identities,
  the window lemma and the finite test on the centred operator.
- [TwoMarkFilms.lean](TwoMarkFilms.lean) proves inclusion-exclusion and
  the three-reading bound, including the reduction from the stationary
  chain path recursion in `Lamp.three_frame_witness`.
- Sharpness for all n is derived above. [Exact tests](test_two_mark_arrow.py)
  verify matrices and gaps through n = 10, and enumerate films through
  n = 7 including the one-state control. Run `atlas/check-two-mark-arrow.sh`,
  `atlas/check-two-mark-films.sh` and
  `sh atlas/check-tests.sh -p 'test_*mark_arrow.py'`.

[Higher orders](MARK_ORDER.md) become possible when each observation
value can represent more states.
