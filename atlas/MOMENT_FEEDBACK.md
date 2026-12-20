# One adaptive transcript, infinitely many independent choices

[Lean proof](MomentFeedback.lean) extending the [single-read bound](MOMENT_ROUTE.md).

Fix a positive error allowance ε per reading. A controller can read the
zeroth moment repeatedly, branch on exact real-valued replies, choose its
next transformation, and decide when to stop. Every branch terminates.
Only transformations count towards the budget t. Each preserves bounded
amplitudes and output j can depend on inputs through j+1. A reading
leaves the state intact. Errors may be correlated and adversarial.

For every such controller and d ≥ 1, there exists **one complete list of
replies and one final answer** compatible with every assignment of initial
amplitudes from index t+r+d onward. All d initial moments are exactly zero.
The offset r depends only on ε. The intermediate amplitudes may vary
with the assignment. The transcript stays fixed.

* At ε = 1/24 take r = 1. With four initial moments and 95 interactions,
  every assignment from index 100 onward fits the same transcript.
* For any ε > 0 it suffices to choose r with (25/12) 25⁻ʳ ≤ ε.
  Adding one mode to this offset reduces the sufficient error by 25.

## How feedback gets the same answers

Start with states sharing a prefix of t+r amplitudes. While at least r
entries agree, the sensor can return a common value. Every controller
then follows the same branch. Each transformation consumes at most one
entry of the shared prefix. Induction on the decision tree gives a common
transcript. Prepending t+r zeros to the zero-moment family supplies that
prefix while preserving zero moments and leaving the distant tail free.

For unrestricted initial states with amplitude ±1 at index k, the exact
worst-case interaction depth is k at ε = 1/24. The common transcript rules
out any shorter decision tree. The adjacent swap route attains k with
one final reading. With the zero-moment promise the proven lower bound
is k−d, and the upper bound remains k.

The quantifiers matter. Some transcripts may reveal much more. This is
a worst-case guarantee about bounded errors. Independent, unbiased noise
could allow averaging, and no lower bound for that setting is claimed.

Run `sh atlas/check-moment-feedback.sh` from the repository root.
