# What knowing the odds buys

Consider the [full-capacity detector](PROBE_RANK.md) at error 0.101.
After n continuing signs a binary prefix message identifies the final
two-reading policy. The sender and receiver share a codebook. The cost
is the average length of that single message.

| Design order | Best guarantee over all laws of the continuing signs |
| --- | --- |
| Specify the law, then design the detector and code | 2 − 2^(1−n) bits |
| Fix one deterministic detector and code before seeing the law | ⌈log₂(n+1)⌉ bits |

For 1,040 sites, n = 20. These bounds are about 1.999998 bits and exactly
5 bits. For n = 1,000 the first stays below two and the second reaches ten.

## Known odds

At every continuing node the probability of the next sign may depend on
the entire prefix. No independence or stationarity assumption is needed.
At capacity the two child candidate sets each omit exactly 49 sites.
One can reverse which group receives the positive weights and which
receives the negative weights. The common candidates have zero weight.
Each child remains a valid detector for its group.

Assign the more probable sign to the child with the smaller mean message
length under fair future signs. Then optimise inside each child using the
conditional law there. Induction shows that the result costs no more than
the original tree under fair signs, with the same final codebook. Fair
signs themselves force the [prefix lower bound](PROBE_FREQUENCY.md).
This proves the sharp worst case over known laws. A particular law can
allow a lower mean.

## Unknown odds

Any continuing history can have probability one. Thus a uniform guarantee
on the mean also bounds the longest used message. A prefix code with a
length limit m has room for at most 2^m policies. The exact state theorem
requires n+1, and the rolling construction achieves that many with fixed
length words. The Lean statement `unknown` is for integer bit budgets.

## Scope

Detection remains correct for every allowed measurement error. Probabilities
weight only the continuing histories for communication accounting. The law
is supplied independently of the design. A law that changes when the probes
are redesigned needs a separate analysis. No cost is assigned to learning
the law, storing the tree, or supplying the shared codebook. The unknown-law
bound does not cover shared randomisation.

[ProbeBias.lean](ProbeBias.lean) proves both design orders. Run
`sh atlas/check-probe-bias.sh` for the Lean check and axiom audit.
