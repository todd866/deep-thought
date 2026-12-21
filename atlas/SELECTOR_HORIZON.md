# What does one more indistinguishable round cost?

Consider two finite deterministic selectors under the [same noisy observation
rule](SELECTOR_HISTORY.md). Active forces agreement, idle gives a fresh
independent fair response. Assume all starting states have positive mass
and all binary histories of length t occur. If the visible distributions
agree for n ≥ t rounds but differ at some later length, **each selector
needs at least 2ᵗ + n − t starting states**.

With at most 2ᵗ+s states each, testing the exact law through t+s+1 rounds
therefore suffices for equivalence at every length. This compares laws
over repeated preparations. It neither identifies individual trajectories
nor bounds the number of samples needed to estimate the laws.

## Proof in Lean

Put the systems on a disjoint union and extend their two starting laws
by zero to the other component. The theorem cost in
[SelectorHorizon](SelectorHorizon.lean) allows overlap as well. It needs
only a deterministic update. Reversibility and stationarity are optional.

The observation channel is invertible on distributions. Equal visible
laws imply equal mass for every hidden word of length n. Thus both
systems must support every such word seen on the union. If the number
of words stops growing at any length k < n, every k-word determines
its next bit. Sliding forward determines all subsequent bits. Equality
of the n-window laws then forces equality forever. Otherwise at least
one word is added at each step from t to n, proving the bound.

## Sharp construction on paper

Choose any t ≥ 1, s ≥ 0. Set n=t+s, p=1/(s+2), q=1−p and u=p q^(t−1).
Start with the weighted [rotating ring](SELECTOR_RING.md). Keep every
orbit with at least two ones. Remove the all-zero fixed point and the
single-pulse orbit. Their combined mass is qᵗ+t u=(n+1)u.

* System A replaces them with a period-n single-pulse orbit and one
  silent fixed point, each state of weight u.
* System B uses a period-(n+1) single-pulse orbit, each state of weight u.

Both are stationary permutations on 2ᵗ+s states. Over n readings the
replacement contributes each single-pulse word once and the silent word
once. In particular the first t choices have the independent Bernoulli
law. Independence need not persist through n. The two models agree with
each other through n, then differ at n+1.

## Observability

At n+1 the signed difference A minus B on hidden words is confined to
zero interiors. It adds u at endpoint pairs 11 and 00 and subtracts u
at 10 and 01. Under the observation channel each endpoint difference
is halved and the interior becomes independent fair noise. The visible
total variation distance is u/2. Comparing just the two endpoints
attains this distance. Equivalently the probability of equal visible
endpoints increases by u/2 in A.

For t=10 and s=1 both models have 1,025 states. They agree through
eleven rounds, and the equal-endpoint probabilities at twelve rounds
differ by 256/59049, about 0.434 percentage points. This pair differs
from comparing the minimum ring against a [single spare](SELECTOR_SPARE.md).

The construction and distance are paper derivations. [Exact tests](test_selector_horizon.py)
check permutations, weights, word counts, equality and noisy distances
for 36 parameter pairs. Run atlas/check-selector-horizon.sh and
python3 -B -m unittest atlas.test_selector_horizon.
