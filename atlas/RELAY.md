# Saving a public bit can cost two internal bits

Two distinct senders each know one arbitrary real offset. Each sends one
private symbol to a coordinator. It can combine or discard the symbols
in any deterministic way and broadcasts one common label. Each reader
has only that broadcast, its identity and its local offset plus a bit
with additive error of magnitude strictly below 0.1. Both readers must
recover their own bits for all inputs. Links are reliable.

## Two optimal choices

| Private alphabets | Broadcast alphabet | Private bits | Broadcast bits | Sum |
|---|---:|---:|---:|---:|
| 3 and 3 | 9 | 2 + 2 | 4 | 8 |
| 5 and 5 | 8 | 3 + 3 | 3 | 9 |

[Relay.lean](Relay.lean) proves that every feasible alphabet triple is
at least one of these rows coordinate by coordinate, and constructs both.
The bit columns follow by rounding each link up separately to a whole
number of bits. The sum counts the common broadcast once.

If a private bit costs p and a broadcast bit costs q, the second row
saves q − 2p relative to the first. A short broadcast wins when q > 2p.
At equal costs the longer broadcast wins. This is accounting for fixed
link lengths. It gives no physical energy per bit.

## Why the fifth symbol matters

Join two private symbols by an edge when some offsets carrying them
can produce the same local observation with opposite required answers.
A self-loop would make decoding impossible. If the graph were two-colourable,
the colour alone would suffice for one reader. The [single-reader lower
bound](TRIO.md) rules that out.

On four vertices every graph that needs more than two colours contains
a triangle. Its three symbols must use disjoint sets of final labels,
even as the other offset varies. Each set needs at least three labels
to serve the second reader. So four private symbols on **either** link
force at least nine public labels, even granting exact knowledge of the
other offset to the coordinator.

Five symbols allow a different geometry. Bin each offset modulo two into
five equal intervals. The eight boxes of the [pair construction](TRIO.md)
each cover two adjacent bins per coordinate. The coordinator selects a
covering box. The reader can decode without learning its exact bin.

The same triangle argument forces at least 24 broadcast labels for three
readers if one private link has only four symbols, compared with the
20-label joint optimum. Both fit in five bits.

## Scope and checks

The earlier [partition bound](PARTITION.md) assumes lossless packing
of independent outputs. This result allows a many-to-one coordinator.
It assumes freely varying offsets, separate one-shot inputs and no
feedback. Correlated offsets, side information and interactive protocols
could change the tradeoff.

Run `sh atlas/check-relay.sh` for the Lean proof and axiom audit.
Run `sh atlas/check-tests.sh -p '*slip*.py'` for the independent graph,
cover and regression checks.
