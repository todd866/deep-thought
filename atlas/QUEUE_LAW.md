# When a hidden state count becomes a probability law

[Hidden queue](HIDDEN_QUEUE.md) counts states compatible with the same
pending messages. That count alone says nothing about how likely they are.
Here a random schedule makes the count operational.

Use a finite reversible binary controller of capacity d with one-bit
history-dependent reply tags. Fix its prepared state. For 1 ≤ n < d:

1. Write a single one.
2. Repeat the following stage n times. Write a zero. Toss a fair coin.
   Heads ends the stage. On tails, delete the sole one, reinsert it as
   the newest write and toss again. All tosses are independent.
3. Delete the sole one a final time. Exactly n zeros remain.

Use a fixed legal tag rule for deleting the one, depending on the
controller state and number of zeros. Lean proves such a rule exists for
the device invariant. It works because removing the unique one always
leaves the same all-zero queue at that depth.

For any such rule, each final controller state has probability at most
**2^(1−n)**. If the controller has exactly 2^(n−1) states compatible with
those n zeros, all of them are equally likely. The earlier parity
construction attains that count. At n = 40 this is 39 bits of min-entropy
for an observer given the final queue, controller, tag rule and start,
with no record of the random schedule, duration or reply transcript.

## Why retrying works

The first zero write is injective. Each retry consists of a deletion
with one of two tags and an injective write of one. A retry thus has at
most two predecessors per state. The display separates fresh entries
(showing zero) from retry outputs (showing one).

Write p for the distribution after the zero write and F for the retry
map. Truncate the output distribution to the first k possible retry
counts. Starting with zero mass, iterate

    q₀ = 0
    qₖ₊₁ = (p + F_* qₖ)/2

where F_* sums incoming probabilities. Each term adds the next possible
retry count with its geometric weight. If p is bounded by b, the fresh
part contributes at most b/2 and the retry part at most 2(b/2)/2.
Their supports are disjoint. Thus each stage halves the maximum possible
probability. Lean proves convergence and normalisation using the exact
partial mass 1−2^(−k). The final deletion can at most double the peak.

There is no fixed upper bound on the number of retries. The mean is one
per stage, giving 3n+2 expected writes and deletions including the initial
and final operations. This is randomness supplied by an external schedule.
Conditioning on that schedule can remove the uncertainty completely.
The model makes no claim about spontaneous randomness or dissipated heat.

[Lean](QueueLaw.lean) defines the geometric mixture by its increasing
partial sums. Run `atlas/check-queue-law.sh` and
`python3 atlas/test_queue_law.py`. The latter computes complete rational
probability laws including periodic retry tails through nine stages,
with and without parity correction.
