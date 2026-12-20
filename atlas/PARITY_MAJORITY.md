# A population can supply a timing signal

A population can keep one relationship stable while another changes predictably.
In the four-member [turnover model](Convention.lean), every replacement preserves
the parity of each triangle. It also flips the parity of the three links incident
to **every** member. An observer who knows one member's starting parity can
therefore tell whether an odd or even number of replacements has occurred.
No member needs to know who was replaced.

What can another process do with that distinction? Consider a reversible
accumulator receiving one yes or no per replacement. Each input acts by its
own fixed permutation. Whenever interrupted it must report the strict majority
so far. Ties are free. Only the reader sees the timing signal.

For an odd maximum length N ≥ 3 these are exact minima in accumulator states.

| Information supplied to reader | Minimum | N = 9 | N = 99 |
|---|---:|---:|---:|
| None | 2N + 1 | 19 | 199 |
| Odd or even | N + 2 | 11 | 101 |
| Exact length | N + 1 | 10 | 100 |

For nine votes or fewer, move clockwise for yes and anticlockwise for no on
an eleven-position dial. A lead of six and a deficit of five both land at six.
The first requires an even number of votes, the second an odd number. In
general the odd modulus flips parity when a negative margin wraps around.
That resolves every ambiguity in range.

## Why one fewer state fails

At odd lengths the reader always sees the same timing bit. The N + 1
unanimous odd histories (both signs) must end at distinct states. Opposite
signs require different answers. A collision within a sign would cancel to
a positive even run returning to the start. One contrary vote would then
have to produce opposite answers from the same state.

If these histories fill all states, the sequence [opposite, v, v] must match
an odd unanimous run of v. A run of three or more lets us cancel two votes
and equate opposite answers. So it matches a single v, forcing [opposite, v]
back to the start. Choose v opposite the odd reader's answer at the start.
Then no run of v of length 1 through N can return there. Its first N + 1
positions, including the start, exhaust the machine. The single opposite vote
must occur before position N because the final position reads v. Appending
v now forces the forbidden return.

[Lean proof](ParityMajority.lean) · [Other two bounds](AnytimeMajority.lean).
Run `sh atlas/check-parity-majority.sh` from the repository root.

## What the population contributes

The same replacements maintain a collective invariant and supply a reusable
timing cue. This suggests asking which capacities attributed to an individual
depend on regularities maintained by its neighbours. The theorem assumes a
known initial reference and matched event counts. It prices only the accumulator.
Counting the external bit as dedicated memory would erase the apparent saving.
It establishes neither an energetic saving nor an account of how life began.

## Sharing the signal

For d ≥ 2 synchronised streams and odd N ≥ 5, the common bit plus d dials
uses 2(N+2)^d nominal configurations, strictly fewer than (2N+1)^d for d
separate optimal untimed machines. This compares specific architectures.
It does not bound an unrestricted joint machine or charge for synchronisation.

One missed pulse flips every strict answer. Yet each pair of streams still
agrees or disagrees exactly as before. In fact a reader can recover all
pairwise agreements with no pulse at all by decoding every dial as even.
This needs equal stream lengths and excludes tied streams.
[Lean proof](SharedPulse.lean) checked by `sh atlas/check-shared-pulse.sh`.
