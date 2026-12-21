# Same local record without a global update signal

[RingAsync.lean](RingAsync.lean) implements the [pulse meter](RING_PULSE.md) on the one-sided averaging chain by atomic local interactions. Sites can advance in different orders, and an attempt may do nothing. A site uses two real samples, a tag cycling through 0, 1 and 2, and its meter. The meter retains an exact real carry and an unbounded count.

## Local rule

Start every tag at zero and initialise both samples to the site's input. A site waits if either neighbour's tag is one step behind its own modulo three. At the left endpoint the missing neighbour is the site itself. Otherwise it averages its current sample with the right neighbour's current sample if the tags match, or its previous sample if they differ. It feeds this average to its own meter, saves its previous sample and advances its tag.

No site reads global time or an unbounded update depth. The proof assigns each site a depth counting successful updates. Adjacent depths stay within one. That invariant lets the tags distinguish ahead, level and behind. Two tags cannot solve this comparison with a common depth encoding and a stateless test of two tags alone. Extra state or a different protocol falls outside that lower bound.

## What is invariant

For every schedule, the cell at local depth d agrees exactly with the synchronous reference at step d. This includes its pulse count and carry. Two schedules therefore give the same local pulse history through any depth both reach. At a common external observation time, different sites can be at different depths. No global ordering of all pulses follows.

If every site is offered updates arbitrarily late, every site reaches every finite depth. The proof supplies an explicit fair schedule. Under the earlier positive rate and bounded tracking assumptions each site eventually registers another event after any stage. Fairness gives no limit on the waiting time in attempted updates.

This removes the requirement for a broadcast clock. It still assumes initialisation, atomic local reads and writes, directed dependencies, and a sequence of attempted interactions. It implements a prescribed recurrence. Physical time emerging from an unordered substrate remains a separate question.

## Verification

Run `sh atlas/check-ring-async.sh` for Lean and the axiom audit. Run `python3 -B atlas/check_ring_async.py` for exact exploration on three inputs, each with nine active sites and a frozen right neighbour. Each exploration visits 6,046 depth vectors and checks 54,414 attempted transitions including waits. The finite window tests safety and order independence. The infinite fair progress result is proved separately in Lean.
