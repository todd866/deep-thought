# Exactly the same finite records with and without a clock

Fix **one** mixing binary source. For every finite observation horizon N
there is a finite reversible machine with an observable alternating phase
whose stationary output agrees with that source on **every** clip probability
through N. Both identify playback direction from eleven bits despite one
substitution. Their clean entropy rates are respectively 2/23 and zero.

The machine depends on N. A single pair agreeing at every length would
have the same process law. Independent repeats of the same bounded clip
experiment do not help. Observing one trajectory across a longer span can.

## A reversible choice register

Use the two words 0M and 01M from [the slip construction](ARROW_SLIP.md),
where M = 1011100010. Call them choices 0 and 1. Their lengths are 11 and
12. Each word gives the first return to M when appended after M. Hence
successive marker spacings recover choices. Restricting the old support
preserves its one-error direction guarantee.

The mixing source chooses independent fair bits at word boundaries.
The stationary word-position chain is irreducible with returns of lengths
11 and 23 to the start of word 0, hence mixing. Its binary factor is
mixing and cannot carry a nonconstant periodic phase. Each word supplies
one bit per mean 23/2 updates. Marker decoding loses at most bounded
boundary information, giving the stated rate.

For m ≥ 1 the machine has a bit p and an m-bit queue x followed by u.
At a boundary emit word x and update

    (p, x u)  →  (1−x, u (x XOR p)).

The inverse reads x from the complemented new bit and recovers p by XOR
with the last queue entry. Thus uniform boundary states are invariant.
The first m choices read out the queue, then choice m+1 is x XOR p.
Every (m+1)-bit string occurs exactly once. This also attains the smallest
possible number of deterministic boundary states for that uniform law,
since every state specifies just one such string.

## The clock is in the record

Let C be p XOR the parity of the number of zeroes in the queue. At the
next boundary C toggles exactly when x is zero, precisely when the word
length is odd. Inside each word XOR C with the offset parity. This phase
flips at every bit, including across joins. It is readable from the output.
Locate the next marker end, decode m+1 following choices, reconstruct the
state there, then propagate parity back by the observed distance. No hidden
initial label is needed. The finite machine is a permutation even at bit
resolution, by expanding each boundary state into its word positions.
It may have several cycles. The stated law uses uniform bit states.

## Equality at stationary bit positions

In both systems choose the starting word with length bias and a uniform
offset within it. Equivalently weight every allowed pair of an (m+1)-choice
prefix and a position in its first word equally. There are 23 × 2^m such
pairs. The stationary weighting follows by advancing through positions
and using the invariant boundary law at joins. Even from the last position
the prefix supplies at least 1+11m bits. Therefore every clip law agrees
through that length, including all joint queries inside the clip. Choose
m large enough for N. Applying the same observation noise preserves equality.

At a known boundary one further choice suffices to distinguish the laws
statistically. The machine predicts it from the first m+1 with certainty.
The independent source matches that prediction with probability one half.
For a stationary start, use the first marker ending after ten observed bits
and take the following boundary. Future choices in the independent model
are fresh there. This gives a finite longer test.

[Lean](ArrowTwin.lean) verifies inversion, register length, prefix readout,
the extra choice, parity update and decoding. [Audit](check-arrow-twin.sh).
[Tests](test_arrow_twin.py) compare integer histograms through m = 9,
check all phases and verify longer-law differences through m = 6.
The stationary weighting, mixing and entropy arguments are on paper.

[Shortest matching loop](ARROW_PERIOD.md) gives a single-orbit construction and an exact minimum period at every bit horizon.
