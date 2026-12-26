# What do reply times remember?

In the [parity controller](HIDDEN_QUEUE.md), 40 pending zeros with one spare
slot allow 549,755,813,888 internal states. We can reach **every one** in
exactly 120 operations. All runs have 40 writes of each value and the same
40 replies, each echoing one with tag zero. Recording only which steps
contain replies recovers all 39 message bits.

This is a reachability result for a specific controller. The earlier
[probability bound](QUEUE_LAW.md) covers a broader class using random
retries. Here the external schedule supplies the message. A uniform message
produces a uniform final state by bijectivity.

## Construction

A writes one, Z writes zero and R removes any pending one. Start with A.
For each of n−1 bits do the indicated block, then finish the whole run with ZR.

| Bit | Block | Reply step in block | New hidden stack from s |
|---|---|---|---|
| 0 | AZR | 3 | prepend 0 to s |
| 1 | ZRA | 2 | flip the top of s, then prepend 1 |

Each block adds a zero and leaves a single one. Capacity n+1 suffices.
Every R immediately follows Z, so the popped tag is zero. The reply
therefore toggles the remaining top to compensate for removing a one.
The final ZR changes odd parity to even. Undo that flip, read the top bit,
pop it and flip the next top if the bit was one. Repeat to recover the
message newest first, the order used in Lean.

For n=2, A AZR ZR ends at 11 and A ZRA ZR ends at 00. Both queues read 00.

## The information can live entirely in the interleaving

Give the controller two spare slots. Begin with AZ. For each bit choose
AZR for zero or RAZ for one. End with R. Every message now gives the same
ordered writes (AZ repeated n times) and the same ordered replies (n copies
of the pair 1,0). Both streams may be recorded exactly. Discarding their
relative order still loses all n−1 bits for uniform messages.

For n=2 the two runs are **AZ AZR R** and **AZ RAZ R**. The reply steps
are respectively (5,6) and (3,6). Both write AZAZ. The hidden registers
end in 11 and 00 before padding. The second spare slot accommodates the
two writes before the first reply in the first run. We have not shown a
minimum capacity across all protocols.

[Interleaving.lean](Interleaving.lean) proves that the new schedule yields
the original register for each message. Reading just the first step of
each three-step block suffices to decode it. The two streams are fixed
constants at given n. The schedule is an external input, so this gives a
way to store temporal order in a reversible state without generating
information spontaneously.

## Scope

[FixedQueue.lean](FixedQueue.lean) checks the restricted active-stack rules
with counts of pending zeros and ones. [QueueBridge.lean](QueueBridge.lean)
proves agreement with the padded permutations in [HiddenQueue.lean](HiddenQueue.lean)
for every successful restricted run from matching states. Its `exact_coverage`
theorem gives a single device for all positive non-full queue lengths. Each
allowed register for n zeros has exactly one (n−1)-bit message at that length.
Run `atlas/check-queue-bridge.sh` and `atlas/check-interleaving.sh`.

In the one-spare-slot version the observer gets aggregate write counts and ordered replies. Write
order also carries information there. Each timing decoder assumes discrete step
positions and a known start. Equal operation counts imply equal elapsed
time only with suitable duration assumptions. This makes no claim about
dissipation or the emergence of a physical clock.

Run `python3 -B -m unittest discover -s atlas -p test_fixed_register.py`
to compare the formula to the original fixed-width register operations for
all 1,023 messages with 1 ≤ n ≤ 10, including every intermediate queue.
