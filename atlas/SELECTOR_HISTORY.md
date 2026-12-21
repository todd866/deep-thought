# How long can a reversible selector look fresh?

A gate either imposes a known parity on a new block or leaves it fair,
as in [the hidden-state spectrum](HIDDEN_SPECTRUM.md). Record agreement
with the target. Conditional on the entire selector history, idle readings
are independent fair bits. The selector is determined by one of M equally
likely starting states and receives no feedback from the probes.

**Exact horizon.** For a reduced activation probability a/b with b > 1,
matching the visible law of t independent rounds requires bᵗ to divide M.
A reversible cyclic tape with bᵗ states attains the bound. Every selector
of that size fails to match some visible probability by round t+1.
This statement is about distributions across preparations. A single run
need not reveal the difference.

## How to test for reuse

Score agreement +1 and disagreement −1. The conditional mean score is
one for an active gate and zero for an idle gate. The mean product of
scores over a set of rounds is therefore the probability that all those
gates were active. For a gate fixed across runs of a protocol with
activation probability 1/3, the two-round mean product is 1/3.
For independent choices it is 1/9. Both have agreement rate 2/3 per round.
For the rotating tape, use rounds 1 and t+1 to expose the same difference.

More generally, multiply the score at each desired active position and
one minus the score at each desired idle position. Averaging this product
recovers the probability of exactly that hidden history. These signed
statistics recover the law, not the path. Their magnitudes can grow as
2ᵗ, so exact identifiability does not guarantee efficient estimation.

## Arithmetic and time

The all-active history has probability aᵗ/bᵗ under independent selection.
Any deterministic selector on M uniform states realises it with probability
an integer divided by M. Coprimality gives the divisibility condition.
A uniform ring of t independent base-b digits with a active symbols reads
every digit once before returning. Its update is a permutation.
For a/b = 1/3 and t = 10 the minimum is 59,049 states. The eleventh
reading cannot preserve the entire independent law at that size.

[Lean](SelectorHistory.lean) uses integer weights. Divide visible by
M·2ᵗ to obtain probabilities. Theorems recover and identifiable invert
the readout, memory and nextRound bound the horizon, and ring, returns
and sharp certify the cyclic construction. [Tests](test_selector_history.py)
enumerate independent idle bits and compare exact output counts.

This bounds selector capacity only. Fresh probe blocks are supplied.
Nonuniform initial weights remove the denominator argument. Even then
full support of all 2ᵗ hidden patterns requires at least 2ᵗ deterministic
starts, by the same inversion and counting. The [infinite tape](STATIONARY_TAPE.md)
explains why the finite-state assumption matters. A periodic selector can
supply a finite run of fresh-looking choices without an irreversible clock.
