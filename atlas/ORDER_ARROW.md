# An arrow of time visible only in the complete order

A reader gets a sequence of distinct labels. With equal prior odds the
sequence was sampled forwards or read backwards. The reader gets relative
order, without positions of missing events or external timestamps.

In this finite model a single bit of the full order lets a reader guess
direction with 99% success. Removing **any one label** brings the best
success rate to 50%. The same construction works for any even number of
events from four upwards and every bias strictly between zero and one.

## Literal reversal

Fix n ≥ 2 pairs of labels in a known block order. For each pair a bit
chooses its internal order. A further bit b tells whether to reverse the
whole list after constructing it. These 2^(n+1) lists are distinct.
One comparison across blocks determines b. Reading the pair orientations
after undoing b recovers the other n bits.

Let z be b XOR the parity of the n original orientation bits. Give each
list with z = 1 probability p/2^n and each with z = 0 probability
(1−p)/2^n. The reference p = 1/2 is uniform on these lists only.
Reversing the list toggles b and therefore z. This step is important.
The two ensembles in [RecordOrder](RECORD_ORDER.md) were not required
to be reversals of one another.

For pairs AB and CD, the four z = 1 lists are DCBA, BACD, ABDC and
CDAB. The four z = 0 lists are their reversals. Drop D. The remaining
orders CBA, BAC, ABC and CAB occur equally often in both classes.

If any label is absent, toggle its pair orientation while keeping b fixed.
The visible order stays unchanged because the pair was consecutive.
This bijection exchanges z classes. Every statistic of a fixed proper
subset thus has exactly the same expectation for all p. Independent
repeated trials cannot improve the guess. Joining views of the same trial
or retaining absolute event positions can invalidate this conclusion.

## What one bit preserves

The forward to backward likelihood ratio is p/(1−p) on z = 1 and its
reciprocal on z = 0. With p ≥ 1/2 and equal priors, guessing forward on
z = 1 succeeds with probability p. No further detail can improve it,
since all histories within a class have the same likelihood ratio.

Lean proves the following divergences in nats, here converted to bits.

    D₂(P || reversed P) = (2p−1) log₂(p/(1−p))
    D₂(P || uniform on the allowed orders) ≤ 1

The first quantity grows without bound as p approaches one. At p = 0.99
it is about 6.50 bits. A binary outcome can carry this much expected
log evidence against a particular distribution that assigns it very low
probability. The uncertainty of the binary direction itself remains at
most one bit. These are different quantities.

The word reversal is an involution. The probability bias is supplied.
No physical law generating the bias, entropy production rate, or cost
of preparing it has been derived. This is a statistical arrow over
histories with an existing order. It does not explain the origin of time.

[Lean](OrderArrow.lean) proves comparison reversal, decoding, normalization,
positivity, invariance for local scores, bit mass, divergence reduction,
the uniform reference bound and unbounded directional divergence.
The decision interpretation follows from the likelihood ratio above.
[Tests](test_order_arrow.py) reverse actual lists and enumerate projections
for two through eight pairs at four biases. Run `atlas/check-order-arrow.sh`
and `python3 -B -m unittest atlas/test_order_arrow.py`.
