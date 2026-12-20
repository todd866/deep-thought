# When can a record distinguish two reversible histories?

Imagine watching three lights change. At each tick one lamp is hidden,
and you can choose which one after seeing earlier readings. Even an
endless record can fit both of these descriptions.

* The parity of the number lit stays constant.
* That parity switches at every tick.

The hidden lamp can supply either missing value. This remains true
even if each lamp individually appears in the record infinitely often.
A sensor reporting the collective parity at two consecutive ticks
would distinguish the cases with two bits.

## The exact criterion

[FrameLaw.lean](FrameLaw.lean) models a state as a bi-infinite tape of
n-bit frames, n ≥ 1. A tick shifts the tape by one. Its inverse shifts
back. Write the frame parity as a + t b modulo two. The shift changes
a to a+b and preserves b. The two behaviours are invariant families
under one reversible map. The model assumes a tick index and imposes
the parity constraint. It does not explain how either arises.

The observer may revisit a frame, including after reading other frames.
Count every address it eventually reads. With unknown a, the transcript
determines b exactly **if and only if it completes at least one even
frame and at least one odd frame**. Two complete even frames still leave
the choice open. For unrestricted coordinate access this costs at least
2n distinct reads, attainable by reading adjacent frames in full.

The stronger statement in `compatible` works for any index set and
any proposed sequence of parities. It fits exactly when it agrees on
every complete frame. At each incomplete frame change one unseen
coordinate to repair its parity. The `adaptive` construction proves by
induction that replaying the answers preserves all future query choices
for causal policies with countably many queries. The repair can use
the entire trace. It is an existence proof, not an online strategy.

## What remains inferable?

`pair` gives a bijection between all tapes with the same transcript
for any two compatible parity sequences. For finite horizons and
uniform sampling within each parity sequence, the likelihoods agree
because each sequence has the same total number of tapes. A bijection
alone says nothing about probabilities of infinite traces.

Consider two independent bits with probability 3/4 of being one before
conditioning on their parity. The first bit is one with probability
9/10 under even parity and 1/2 under odd parity. Both readings remain
possible either way. This negative control separates certainty from
evidence. The theorem also excludes direct collective sensing and
extra equations linking individual bits across frames.

Run `sh atlas/check-frame-law.sh` for the Lean audit and
`sh atlas/check-tests.sh -p 'test_frame_law.py'` for exact finite checks.
The [phase comparison](PHASE_PARITY.md) treats continuous ensembles.
Transferring the temporal criterion to coupled oscillators remains open.
