# Reading agreement while the clock keeps moving

The [relay](RELAY_STREAM.md) reaches all ones after (3^k−1)/2 ticks from zero. A detector can recognise the event without simultaneously inspecting all k cells. Start a message at the left edge every tick. Each site passes it on one tick later, keeping it true only if the site currently reads 1. The last site reports the original agreement exactly k−1 ticks late. For five cells the event occurs at 121 and the message arrives at 125. The timestamp matters if the message is to trigger a measurement. Sampling on arrival shifts the phase.

A [two-mark reversible reader](MATCHED_DELAY.md) preserves the sampling interval by delaying both marks equally.

## Why a moving observer can recover a snapshot

Read cell i at tick i, starting with cell 0 at launch. These k trits determine every initial trit, even for arbitrary starting configurations. Knowing the first cell at launch suffices to undo the first update of its neighbour. Now that neighbour is known at ticks zero and one. Both readings let us undo two updates of the next cell. Continue across the chain. Each update is a permutation once the old left value is given. This also works for an arbitrary external drive at the first site, since later boundary changes cannot overtake the reader.

For this rule a triangular region filled with ones satisfies every downstream update. The staggered record therefore reads all ones exactly when the simultaneous snapshot was all ones. A running conjunction recognises it. Any binary sequence of pass and fail readings is possible, because the map between ternary snapshots and staggered words is bijective.

## What reversibility costs

For a single pass over k sites the answer is one bit. With irreversible updates two message states suffice. If each input must act injectively on the message, **exactly k+1 message states are necessary and sufficient**. The one-pass reader starts prepared. It cannot revisit cells, write scratch data elsewhere, or hide a failure in a changed arrival time. The bound allows different permutations at every position.

Consider the k+1 words consisting of a passes followed by k−a failures. Suppose two yield the same final state, with a < b passes. Cancel their common last k−b failures using reversibility. Now append k−b passes instead. One word is perfect and the other contains failures, yet the detector gives the same answer. Conversely, advance a dial modulo k+1 on each pass. Read success at position k. The input-conditioned moves are permutations.

For k = 100 this means 101 states, encodable in seven bits, for one reversible message. A pipeline with several messages in flight requires additional storage. This is a state count, without a heat or reset model.

## Verification

Run `atlas/check-diagonal-read.sh` for the [moving record and pulse](DiagonalRead.lean), and `atlas/check-reversible-scan.sh` for the [sharp capacity bound](ReversibleScan.lean). The two results meet at the unrestricted binary input alphabet. The latter uses the common-continuation definition from [ReversibleMajority](ReversibleMajority.lean).

Run `python3 -B atlas/test_diagonal_read.py` for every starting configuration at lengths 1 through 8 and two successive periods of overlapping messages.
