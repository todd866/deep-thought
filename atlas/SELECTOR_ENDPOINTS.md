# One bit at the first distinguishable window

Compare two stationary finite deterministic selectors in the independent
[noisy gate model](SELECTOR_HISTORY.md). All starts have positive mass.
All binary selector words of length t occur. The visible laws agree up to
length n > t and differ at n+1. Suppose at least one selector has just
2ᵗ + n − t states, the [minimum for that delay](SELECTOR_HORIZON.md).

**At length n+1 the absolute difference in the probabilities of equal
first and last visible readings equals the total variation distance of
the full visible laws.** This is a single-run, equal-prior binary decision
result. To make the optimal decision, choose the model more likely to
give equality if the endpoints agree and the other model otherwise.
Success is (1 + TV)/2. Repeated runs, unequal priors and estimating
parameters are different tasks. The test assumes the window is supplied.
The timing and memory needed to recognise its end are separate costs.

## How the proof fits together

On the disjoint union take S to be all occurring length-n selector words.
Equal visible laws imply equal selector word masses by signed inversion.
The word count must grow at every step through n, or no later divergence
is possible. Minimal memory leaves exactly one more word at n than at
n−1. Hence just one length-(n−1) interior u admits both continuations.

Let D(v,a,b) be the difference of hidden probabilities for a, then v,
then b. Its row sums vanish by agreement on prefixes. Its column sums
vanish by stationarity and agreement on suffixes. If a difference occurs,
both continuations must occur, so v = u. At u the matrix has equal
diagonal differences d and off-diagonal differences −d.

Each endpoint passes independently through the same noisy channel. For
visible interior y with conditional probability K(u,y), the visible
difference is d K(u,y)/4 on the diagonal and its negative elsewhere.
Summing over y cannot cancel any differences of opposite sign.
The full TV and absolute agreement gap both equal |d|/2.

[Lean](SelectorEndpoints.lean) proves the word count identity (tight),
unique branching, matrix localisation, attenuation and the equality of
TV and agreement gap (oneBit). The application above connects the lemmas
on paper. In particular oneBit takes the prefix and suffix balances,
support condition and product-channel representation as premises.

## Boundary and checks

With n = t = 2, use four equally weighted states (a,b). Update to
(b,a XOR b) in one model and (b,a XOR NOT b) in the other. Read a.
Both permutations have all four two-bit words. Their third hidden
reading fixes opposite three-bit parity. Even the complete endpoint
pair has identical laws. The noisy three-reading laws still differ.

[Tests](test_selector_endpoints.py) check that exception, enumerate
small supports and compare the endpoint statistic with full noisy TV
on 30 sharp pairs. Run atlas/check-selector-endpoints.sh and
python3 -B -m unittest atlas.test_selector_endpoints.
