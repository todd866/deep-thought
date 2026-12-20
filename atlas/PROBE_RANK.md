# The exact memory behind a three-symbol detector

At full capacity, a detector with n preliminary readings and two final
readings needs exactly n+1 distinct final policies. The smallest number
of bits selecting the final policy is the least m with 2^m ≥ n+1.

| Total readings | Candidate sites | Continuing sign histories | Required final policies | Bits |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 60 | 1 | 1 | 0 |
| 3 | 109 | 2 | 2 | 1 |
| 4 | 158 | 4 | 3 | 2 |
| 19 | 893 | 131,072 | 18 | 5 |
| 22 | 1,040 | 1,048,576 | 21 | 5 |
| 102 | 4,960 | 2¹⁰⁰ | 101 | 7 |

The model uses the [fixed three-symbol comparator](PROBE_THREE.md), one
positive unit pulse or silence, signed linear probes of squared norm at
most one, and adversarial error at most 0.101. Each sign history can
occur under silence. An alarm terminates the search. This counts states
at the boundary before the last two readings, excluding the program,
clock and other implementation resources.

## Why counting sites alone missed the minimum

A final policy covers at most 60 sites. Dividing 1,040 by 60 gave
[the earlier lower bound](PROBE_WIDTH.md) of 18. This ignored how
candidate sets are nested along a path.

At capacity, both children of each preliminary comparison are full,
even after removing any padded candidates outside the parent. Each
child loses 49 sites, and together the children cover the parent.
Follow one child and count the final policies it requires. Every one
already has to cover 60 sites inside that child. Choose a site missing
from it. The other child retains this site and some descendant policy
must handle it. Reusing any of the counted policies for that site would
make it work on 61 sites, contradicting the two-reading bound.

Thus each step back toward the root forces at least one additional policy.
The [retained-block construction](PROBE_CARRY.md) attains this bound.
At 893 sites, for example, the older counting bound allowed 15 states
and hence four bits. The sharper argument forces 18 states and five bits.

[ProbeRank.lean](ProbeRank.lean) proves both directions for every n.
Run `sh atlas/check-probe-rank.sh` to verify the six theorems and audit
their axioms. The result concerns this detector family and noise level.
