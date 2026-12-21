# How much memory does the best comparison need?

Keep the [eight-event return experiment](METRIC_RETURN.md). Hidden sites receive a uniformly random permutation of six names before each run, held fixed within it. The two visible symbols A and B stay fixed. Measure discrimination by the absolute difference between the two probabilities of answering yes. This is a single-run criterion. It does not optimise estimation accuracy across repeated trials.

## Best one-bit answer

Ask whether events **seven and eight involved the same participant**. The probabilities are 11/168 for K₃,₃ and 5/56 for the prism. The gap is 1/42, six times the earlier first-versus-eighth gap. This equals the total variation distance of the full eight-event laws. With equal priors the best single-run success probability is only 43/84, about 51.19%.

## Best one-bit memory

Allow arbitrary processing of the first seven events. Only a memory state passes to the final decision, which also sees the eighth name. The observer knows when to make the decision. A device with a primitive equality sensor would have a different memory budget.

* With one memory bit, split the six names into two equal groups. Remember the group at event seven and report whether the eighth hidden participant belongs to the opposite group. Use any fixed group if event seven is visible, and answer no for visible endings. This achieves 1/70, exactly 60% of the full gap.
* Six memory states suffice to retain the seventh hidden name. Any fixed fallback works on a visible seventh event. Six states are necessary for the full gap, even if the encoder can inspect the entire prefix. A fixed-width binary implementation needs three bits at this boundary.

## Why the bound holds

Subtract the prism law from the bipartite law. Direct enumeration finds 150 nonzero differences among 400 nickname records. After random relabelling there are 21,600 informative seven-event prefixes. In each, A and B and four distinct hidden names occupy the first six places. The seventh site j is a new hidden name. One hidden name k remains unseen.

For any such prefix the signed mass at the eighth event, in units of 1/(720 × 5040), is −4 for j, zero for k and the visible sites, and +1 for each of the four earlier hidden names. Every ordered pair (j,k) has 720 prefixes. The final repeat test collects the entire negative mass. Equivalently, the optimal positive answer accepts all four alternatives and rejects j. There are 6 × 5 × 4 = 120 positive transfers after averaging, each worth 1/5040.

Each memory state defines a set of accepted final names. A set of size b separates at most b(6−b) ≤ 9 ordered pairs from rejected to accepted. Each pair allows four choices of missing name. Two states can therefore collect at most 72 transfers, attained by complementary triples. For full separation consider the six prefixes with k immediately after j in cyclic order. No response set can serve two such prefix types perfectly. Complementing the answer covers the opposite sign. Randomisation cannot improve the bound since it averages deterministic strategies.

## Verification boundary

[MetricOptimal.lean](MetricOptimal.lean) proves the transfer bounds, split construction, and minimum and sufficient state counts for the reduced decision problem. The upper bound even allows a different selected response per transfer. The reduction from the network is a separate exact calculation.

* `sh atlas/check-metric-optimal.sh` audits nine Lean theorems.
* `python3 -B atlas/check_metric_optimal.py` checks the full signed law, every informative prefix, all 4,096 two-state response pairs and the six-state certificate.
