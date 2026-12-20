# What an output histogram hides

In the [two-reader relay](RELAY.md), three deterministic choices of public
label are all optimal. They use the same private bins, the same eight
boxes and the same decoders. They recover both bits correctly for all
real offsets and allowed errors. Over the 25 equally weighted bin pairs
they also produce exactly the same counts for every public label.

The following three cells are the only places where these rules differ.
Bins and labels are numbered from zero.

| Input bins | Rule 0 | Rule 1 | Rule 2 |
|---|---:|---:|---:|
| (0,2) | 6 | 6 | 7 |
| (4,2) | 4 | 7 | 6 |
| (4,3) | 7 | 4 | 4 |

**One diagnostic input suffices.** Set the real offsets to (9/5, 1)
and record the public label. Looking only at the decoded bits cannot
distinguish the rules. For n copies, each independently configured, the
same probe in every copy identifies all choices simultaneously. All 3^n
rules have the same **joint** label counts over the full product grid.
This does not assume that independent copies achieve the optimum for
2n readers. Unequal input weights or input-labelled records may distinguish
the rules.

[Selector.lean](Selector.lean) checks the box constraints against fixed
anchors, supplies correct relay codes, proves the probe and counts the
distinct batch functions. A permutation of the input grid carries one
rule into another, preserving every sum of a natural-valued function
of the output. The proof covers every finite batch size.

## A general audit

Give [collision](selector_audit.py) a list of permitted outputs for each
input. It returns two distinct valid tables with identical output counts
or None when no pair exists. The inputs have equal weights and each row
may choose independently. The check considers all valid tables, not just
the ones already observed.

Draw a bipartite graph joining inputs to their permitted outputs.
A cycle lets us choose alternating edges in two ways, preserving every
output count. Conversely, if two tables differ but preserve counts,
orient their differing choices in opposite directions. Every vertex
then has equal indegree and outdegree, so the nonempty difference contains
a directed cycle. This argument is on paper. The Python tests check the
detector against exhaustive enumeration of all 2,401 relations with four
inputs, three outputs and no empty row.

This audit was motivated by [Candler, chapter 13](https://hexagonmath.org/pdf/2612.00598v2#page=145).
Here all three rules meet the decoding contract. A disagreement becomes
a defect only if the specification also fixes the selection rule.

Run `sh atlas/check-selector.sh` and `sh atlas/check-tests.sh -p '*slip*.py'`.

## Census of adjacent boxes

[Exhaustive Python test](test_slip_census.py) over all 1,081,575 choices
of eight distinct adjacent cyclic boxes on the 5 × 5 grid found 400
covers. In 100 covers the counts identify every rule. In 200 the largest
family with matching counts has size two. In 100 it has size three.
The detector agrees on every cover. These counts retain grid coordinates,
ignore box ordering and concern only selectors obeying box membership.
