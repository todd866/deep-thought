# The memory left behind by a decisive observation

In the [selector evidence stream](SELECTOR_STREAM.md), the reading 000
is impossible under B. It settles the decision for A permanently. A
decision-only accumulator can merge all such histories into one state.
A reversible update for this reading must preserve every distinction
present just before it arrived.

## A finite theorem

Suppose a deterministic machine makes the exact equal-prior decision
on every list through length 3N. Assume only that the memory update
for 000 is injective. Then at depth N it reaches at least

    (N+1)(N+2)/2

different states. [Lean](SelectorRetention.lean) proves this using just
000, 001 and 010 as witnesses. At depth n there are n+1 distinguishable
prefixes of 001 and 010 by the common-suffix test. Each can still be
made to favour B by appending 2n copies of 001. None can coincide with
a state reached by appending 000. The latter states already number at
least the entire previous width. Adding the bounds yields the triangle.

The theorem bounded uses a summary at each depth and a fixed injective
update for 000. Theorem machineBound applies it to a machine. The proof
allows arbitrary irreversible updates on every other input. It measures
reachable states, not the number of output decisions.

## Exact widths with a known clock

For the restricted three symbols, store counts of 000 and 010. The
known depth supplies the count of 001. This realises exactly the triangle
at each cut. Modular increments with modulus above the maximum run
length are permutations on the surrounding register. With no time
limit use integer translations. This construction counts reachable
states at a cut, not the full allocated register across all depths.

For all six likelihood labels and unrestricted future use, the analogous
paper result at depth n ≥ 1 is

| Memory rule | Reachable states |
|---|---:|
| Merging allowed | 1 + C(n+4,4) |
| Injective on 000 | C(n+5,5) |

Here C denotes the binomial coefficient. The [histogram argument](SELECTOR_STREAM.md)
distinguishes C(n+4,4) finite likelihoods at depth n. Every such likelihood
can still be overturned by enough 001 readings. The Lean theorem histogram
sums this many new states at each step, conditional on that distinguishability
premise. Conversely, all six counts determine the decision and each input
increments one count reversibly. Only five counters are needed when the
depth is supplied. The distinction between finite likelihoods and their
exact count for unrestricted continuations remains a paper argument.

| Depth | Merge allowed | Reversible | Bits at that cut |
|---:|---:|---:|---:|
| 10 | 1,002 | 3,003 | 10 vs 12 |
| 100 | 4,598,127 | 96,560,646 | 23 vs 27 |
| 1,000 | 42,084,793,752 | 8,459,043,543,951 | 36 vs 43 |

This concerns the memory itself conditional on the input. A globally
reversible device could export the displaced distinctions into another
register or the environment. The argument does not give an energy cost,
a Shannon entropy, or a requirement to remember the entire input order.

[Tests](test_selector_retention.py) check modular transitions, widths and
the exact decisions on every raw input sequence through five readings.
Run atlas/check-selector-retention.sh and python3 -B -m unittest
atlas.test_selector_retention.
