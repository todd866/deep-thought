# How many interactions make a collective phase readable?

Six phases encode a message in their sum modulo one turn. Set five
freely and choose the sixth to produce the desired sum. Any five
initial phases are compatible with every message. After three rounds
of reversible pair interactions, one phase can carry the exact sum.

| Parallel rounds | Minimum final channels for six phases |
| --- | --- |
| 0 | 6 |
| 1 | 3 |
| 2 | 2 |
| 3 | 1 |

## The threshold

The general condition for this sum code is k × 2^t ≥ d, with d initial
channels, t rounds and a budget of k final channels. The final decoder
may combine its readings freely. The schedule and read locations are
fixed in advance.

The lower bound applies to any [hidden message](MESSAGE_COST.md)
and arbitrary updates with at most two fixed input channels per output
per round. An output can depend on at most 2^t original channels.
If the k outputs together miss one input, varying that input can still
change the message to any alternative while preserving every reading.

For the upper bound, pair active channels and apply (x,y) ↦ (x+y,y).
Keep the first channel active and leave an unmatched channel active.
The second value remains available to invert the update by subtraction.
After t rounds, at most k active channels suffice, and their sum recovers
the message. Lean proves the equivalence for every nontrivial abelian
group and verifies continuity in both directions for topological groups.

The full state retains all its degrees of freedom. Only the number of
channels needed to read the sum decreases. Continuity of the map in
its inputs does not establish that continuous-time evolution can realise
it on the same space. No energy, noise or physical duration model is assumed.

[Lean proof](Gather.lean) · [Verification script](check-gather.sh)
