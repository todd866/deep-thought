# Which histories are invisible to local observers?

The [deadline model](RECORD_CHANGES.md) recovers a release order from
the visible sets when every coordinate changes. Here no deadlines are
supplied. Two questions arise. Can pairwise prerequisites explain a
complete collection of records? Can local observations tell us when
that explanation fails?

## A test for an order model

A record is the set of events already registered. Define i ≤ j when
every allowed record containing j contains i. This is a preorder.
A system described solely by prerequisites permits every downward
closed set for that relation. It permits the empty and full records.

The recovered model is exact precisely when the allowed family is closed
under arbitrary unions and intersections, including empty ones. This is
the established [Alexandroff correspondence](https://math.uchicago.edu/~may/REU2024/FiniteSpaces24.pdf#page=22).
The intersection of all records containing j gives its prerequisites.
A downward closed set is the union of these intersections for its members.
Mutual prerequisites make events inseparable in this description.
Observed implication alone gives no causal direction beyond the convention
that registered events accumulate.

For finite input the [audit](record_order.py) checks endpoints, binary
unions and binary intersections. Failure supplies a missing record
predicted by every pairwise implication. Supply the complete allowed
family. With a sample a missing record could just be unobserved.

    from atlas.record_order import audit
    audit("ABC", ["", "A", "B", "C", "AC", "BC", "ABC"])

The union of A and B is missing. The pairwise model permits AB.

## All proper subsets can miss a forbidden configuration

Allow every record except one nonempty proper set B. Every assignment
on a proper subset extends to a permitted record by choosing a missing
coordinate to disagree with B. For at least three events this can hide
a genuine failure of the order model. If B contains two elements it is
a union of two permitted deletions. If its complement contains two it
is an intersection of two permitted extensions.

Even when observers see whole relative orders, any ordering on a proper
subset extends to one avoiding B as a prefix. Hide one event k. If k is
in B put it last, otherwise put it first. Every visible order survives.
This statement concerns possibility. Frequencies may change.

## Matching every proper order distribution

Pair the events into fixed consecutive blocks. Toss a bit per block to
choose its internal order. Compare the uniform ensembles with even and
odd parity of the bits. With two blocks the ensembles are

| Even | Odd |
| --- | --- |
| A B C D | B A C D |
| B A D C | A B D C |

The full orders never coincide. Remove D and both give ABC and BAC
equally often. The same holds for any omitted label at any number of
blocks. Flip the orientation of a block with an unobserved event. This
bijection swaps parity while preserving every comparison still visible.
Thus even the frequency of any test on the restricted order agrees.
For 100 events the full order reveals a bit hidden from every fixed
99-event subset observed over independent runs.

The observers see only relative orders. Absolute positions, timestamps
and overlapping views linked to the same run can break the equivalence.
This is a classical encoding example. The directions within each block
are explicitly chosen. No physical origin of the parity restriction or
arrow of time is inferred.

[Lean](RecordOrder.lean) proves reconstruction, the missing-set and
relative-order extension results, equal test counts and full decoding.
[Tests](test_record_order.py) check all 256 three-event families, missing
prefixes up to six events and parity ensembles through eight pairs.
Run `atlas/check-record-order.sh` and `python3 -B -m unittest atlas/test_record_order.py`.
