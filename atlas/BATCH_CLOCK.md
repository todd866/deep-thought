# A clock selected by the cost of clearing memory

[Retention clock](RETENTION_CLOCK.md) rewarded each growth step equally.
Now give a strict inclusion reward r and charge c(d) for dropping d facts
on any edge, including replacements. Records are sets of size at most B.
Compare closed walks by mean net reward per edge. The period can now depend
on the preferred clearing size even when the memory has spare capacity.

## The bound and its witnesses

Let p > 0, r = p + q and c(0) = 0. Suppose p d ≤ c(d) + q for all
0 ≤ d ≤ B. Then mean net reward is at most q. On each edge the net reward
is at most q + p times the signed change in record size (that is, q + p Δsize).
A growth edge increases size by at least one. A non-growth edge loses at
most d in size. Summing cancels the size changes.

Equality requires each edge to add exactly one fact or remove a batch d
without any additions, with p d = c(d) + q. Conversely these rules suffice.
If a batch d attains equality and there are d distinct available facts,
write them one at a time from empty and clear them together. This attains
mean (r d − c(d))/(d+1) = q. One can compare rational scores by scaling
all payments to integers.

When the only permitted clearing size is k, every optimal step changes size
by +1 or −k. Both advance the same clock by one modulo k+1. Capacity B can
be much larger. This applies to walks attaining the bound, which may be
unattainable at a prescribed length.

## Example and failure case

Set c(d) = d². At reward r = k²+2k for positive k ≤ B, take p = 2k and
q = k². The price gap is (d−k)². With k = 2 and B = 4, both walks below
earn 4 per step. Numbers denote sizes of nested prefix sets.

    0 1 2 0 1 2 0
    0 1 2 3 4 2 0

Reading either modulo three gives 0 1 2 0 1 2 0. The second walk clears
twice in succession. The clock survives without a regular clearing schedule.

At r = k²+3k+1, p = 2k+1 and q = k(k+1), the gap becomes (d−k)(d−k−1).
Both k and k+1 work if capacity permits. The corresponding simple walks
return after k+1 and k+2 steps. A phase read solely from the current record
that ticks on every step of both must have period dividing both lengths,
hence period one. At reward 5 these are the two- and three-step walks.
A particular walk can still have a clock. No common nontrivial readout
works across all optima at the tie.

These are incentive assumptions. The model presupposes ordered edges and
compares performance across walks. It supplies no relaxation dynamics or
derivation of the quadratic charge from heat, work or erasure.

[Lean](BatchClock.lean) proves the bound and equality conditions, phase
law, quadratic certificates and obstruction from consecutive return lengths.
Run `atlas/check-batch-clock.sh` and `python3 atlas/test_batch_clock.py`.
