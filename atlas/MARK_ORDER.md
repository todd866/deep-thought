# How many observations can hide a direction of time?

A six-state system can give the exact statistics of independent fair
coins at **any three distinct times**, yet distinguish a film from its
reverse at four chosen times. In the example below the probabilities of
seeing four ones are

| Frames sampled | Probability |
|---|---:|
| 1, 3, 4, 5 | 1/16 + 1/16384 |
| 1, 2, 3, 5 | 1/16 |

Each row describes an ensemble of runs. The difference is exact and
small. The sample size needed for reliable detection is a separate cost.

More generally, consider a finite stationary Markov chain and a fixed
binary function of the current state. Suppose every sample of up to r
distinct times has the law of independent tosses of the same coin.
For r ≥ 2 the minimum number of hidden states allowing a directional
record is **2r**. The construction can make every transition positive.

## What counts as a mechanism?

Here direction means an asymmetry of recorded probabilities under
playback reversal. Three different things have to be explained.

1. Which differences in the underlying state survive a readout?
2. Can that readout be stored and reused by another part of the system?
3. What distinguishes the orientation in which those stores accumulate?

These examples answer the first question. They assume an ordered index,
a transition law and an observation map. They cannot explain the first
appearance of an order.

For an upstream theory of time, a useful candidate for a mechanism is a
constraint among possible whole configurations. Suppose one physical
record carries another as a retrievable part along with an independent
distinction. An inclusion relation between records can then be defined
without a clock. A candidate mechanism should explain which carriers
realise the readout, what keeps the relation stable, and what alternative
configurations become possible if the coupling is removed. Counting
distinctions alone gives an order by refinement. It takes an additional
argument to identify that order with experienced succession.

If the allowed configurations and their weights have a symmetry
exchanging the two orientations, then every directional statistic that
changes sign under that symmetry has zero mean. Pair each configuration
with its image. A typical record might still have a local orientation,
paired with a record of the opposite orientation. A theory should specify
whether it explains this local effect or a preference across the ensemble.

## A sharp lower bound

Write p for the chance that the light is on. Assume 0 < p < 1, since
otherwise the output is constant almost surely. Restrict the transition
power P^d to its lit rows and columns and call this matrix T(d). Gaps d
are strictly positive. Let f be the stationary distribution conditioned
on light and v the all-ones column on the lit states. The conditional
probability of further light at the prescribed times is

    F(d₁,…,dₘ) = f T(d₁) … T(dₘ) v.

Times between those visits are unrestricted. If F always equals p^m,
inclusion-exclusion gives every binary pattern its independent weight.
A detectable direction therefore forces a departure. The same reasoning
applies to the dark states with probability 1−p.

Choose a shortest departure with m gaps, so m ≥ r. For j = 1,…,m take
the column obtained by applying the suffix after j gaps to v. For
i = 1,…,m take the row f times the first i factors minus p^i f.
Pairing row i with column j gives zero for i < j, since both products
are shorter than m. The diagonal is F(d₁,…,dₘ) − p^m throughout.
Triangularity forces at least m independent columns. Applying the bound
separately to light and dark gives at least r states of each kind.

[MarkRank.lean](MarkRank.lean) proves the rank argument for arbitrary
linear representations and the resulting two-space bound. Its hypotheses
are the two conditional moment laws and their eventual departures. The
reduction from an asymmetric binary record above uses inclusion-exclusion.
The Lean gap labels count intervening blanks, starting at zero.

## Attaining 2r states

Use r lit and r dark states. Write u for the lit indicator, p = 1/2,
a = u − p·1 and D for multiplication by u. Let b₁,…,bₗ and x₁,…,xₗ be
bases of zero-sum contrasts supported on light and dark respectively,
where l = r−1. Write wᵢ = bᵢ + xᵢ. Together with 1 and a the b and x
vectors give a basis of the state functions.

Set P = J + εN, with J averaging uniformly. Specify N on columns by

    N1 = 0,    Na = w₁,
    Nbᵢ = wᵢ₊₁ for i < l,    Nbₗ = a + bₗ,
    Nxᵢ = −Nbᵢ.

All images have zero mean. For small positive ε every entry of P is
positive, both row and column sums are one, and P^d = J + ε^d N^d for
d ≥ 1. The uniform distribution is stationary.

Start with the rightmost u and process gaps from right to left, applying
D P^d each time. On u the result is p u plus ε b₁ only if d = 1, and
just p u otherwise. On bᵢ with i < l the result is ε bᵢ₊₁ for d = 1
and zero otherwise. This follows from Nwᵢ = 0. An excursion from u
through the contrast coordinates needs at least r gaps to return to u.
Averaging kills all unfinished excursions. Thus k ≤ r marked observations
have probability p^k. Expanding the dark indicators as 1−u proves full
independence for all samples of that size.

For gaps (2,1,…,1) with r−1 ones, the first r−1 actions reach bₗ.
Since N²bₗ = w₁ + a + bₗ and Da = (1−p)u, the probability exceeds
p^(r+1) by p(1−p)ε^(r+1). In reverse the first action has gap two,
so no excursion can finish. There is no shorter directional film than
r+2 frames. The only way to get r+1 observations in r+1 frames is the
full consecutive set, unchanged by reversal. All proper subsets have
independent laws, and inclusion-exclusion finishes the argument.

The six-state example uses r = 3 and ε = 1/8 with the integer contrasts
in [the exact tests](test_many_mark_arrow.py).

## One extra state permits complete mixing in four steps

Take r lit states and r+1 dark ones, p = r/(2r+1), and an extra dark
contrast z. Replace the last rule for bₗ by Nbₗ = z, keep Nxₗ = −z,
and set Nz = a. Then N⁴ = 0 and P⁴ = J. The same delayed return has
the same excess formula. Two hidden states observed four or more steps
apart are independent, even though a chain of shorter gaps can carry a
directional relationship of arbitrarily high order as r increases.

Both examples admit an invertible extension. Use rational transition
probabilities with common denominator q. Allocate qPᵢⱼ labels from
input state i to output state j. Each output receives exactly q labels,
so numbering these arrivals gives a bijection on the state and a q-valued
symbol. Feed the bijection independent uniform symbols from a two-sided
tape, writing the outgoing symbols on the spent side. Each step can be
undone. The orientation of the tape interaction is supplied. Invertibility
alone does not select the direction in which to read it.

## Verification

The constructions for arbitrary r are paper derivations. Exact tests
check both through r = 6 for all gaps up to four, and every binary film
through the first directional length for r through 7. The tests check
positivity, both stochastic sums and the power identities extending the
gap calculations. Run `atlas/check-mark-rank.sh` and
`sh atlas/check-tests.sh -p 'test_*mark_arrow.py'`.

See also [the two-state light](TWO_MARK_ARROW.md) for the separate
question of how far apart three observations must be.
