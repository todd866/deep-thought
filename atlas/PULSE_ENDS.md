# How much of a reversible clock must a computer see?

Imagine two readers watching a long chain. The first sees everything
except the last site, with perfect recall of the entire past and access
to the entire future. The second sees only the two ends.

**If neither reader has a preferred bit label or a marked starting
instant, only the second can extract a nonzero signed count per cycle.**
A concrete comparison at the ends can move a tape. Reverse the source
midway through a computation and the same rule undoes the operations.

The [previous reader](PULSE_DIRECTION.md) could run a program using
nearby sites because its coupling distinguished absolute 0 from absolute
1. What does a machine need if it can only compare the symbols?

## The experiment

Use the reversible [exchange network](PULSE_ECHO.md#why-the-source-repeats)
with levels 0 through D, D ≥ 1, and a nonempty starting boundary.
Each site is an edge carrying two symbols, older and current. Each
symbol can be blank or a bit. At launch all current bits b are
arbitrary. The older bit repeats the current one at level 0 and is its
opposite everywhere else. Branches and mergers are allowed.

One crossing takes T = 2D + 3 updates. After 2T the launch recurs
with both boundaries complemented. After 4T the whole state returns.

A reader sees both symbol layers on a fixed set of named sites S. It
returns an integer J for a cycle. We require three symmetries.

* Exchanging 0 and 1 everywhere together leaves J unchanged.
* Starting the cycle at any other point leaves J unchanged.
* Reversing the dynamics by exchanging the layers negates J.

The last two conditions apply to states that return after 4T updates.
The first still allows the reader to tell whether two bits agree.
The reader knows which end is which. We impose no memory bound.

## Why a missing end defeats unlimited observation

Complement the bits at any selection of sites, leaving blanks alone.
This operation commutes with the exchange rule in both directions.
Changing an unseen initial bit is therefore invisible for all time,
even though the pulse itself travels along the chain.

At launch, reversing the source complements the current bits everywhere
except at the near boundary. If S misses that boundary, the reader sees
exactly a global relabelling. If S misses the far boundary, the same
reversal looks like a half-period shift followed by global relabelling.
In either case J must be unchanged and also equal its negative.

Conversely, **one site at each boundary suffices**. For any reader
restricted to those two sites i and j the launch response must be

    J(b) = K × (−1)^(bᵢ + bⱼ),

where K is its count on the all-zero preparation. K can be zero.
The next rule gives a nonzero example.

## A comparison that drives memory

Sample only when the near site repeats a nonblank bit and the far
site alternates between two nonblank bits. Give +1 for equal current
bits, −1 for unequal bits, and zero when the sampling condition fails.
Add the samples immediately before and after each update. This sum
is always −1, 0 or +1. Apply the inverse of a supplied reversible
program step, do nothing, or apply the step respectively.

| Depth | Cycle length | Net steps if the ends start equal | Net steps if unequal |
| --- | ---: | ---: | ---: |
| D = 1 | 20 | +4 | −4 |
| D ≥ 2 | 8D + 12 | +12 | −12 |

On the outward crossing, the initial sample contributes once and the
sample at offset three contributes twice when D ≥ 2. The return crossing
gives the same net count. Complementing both boundaries preserves
agreement, so the second round trip repeats that count. These numbers
belong to this coupling. We have no optimality claim for its speed.

With the [tape writer](EXCHANGE_ROTOR.md) the signed count is an actual
head displacement. After any number of updates, swap only the source
layers and run for the same number again. The program memory returns
exactly to its initial state. This reversal works from every legal
source state, even away from the prepared cycles.

## Which higher-order relationships can carry a sign?

Write F(b) for the reader's response at launch. Complementing either
boundary alone negates F. Complementing all bits together preserves F.
With access to the whole network these three conditions are also
sufficient for any integer response. A reader can recognise launches
from the pattern of repeated and alternating bits, sum F over those
launches in a cycle, and divide by two. There are exactly two launches
of the original orientation, and F has the same value on both.

For a finite network, the Walsh coefficient of a set A measures how
the response varies with the parity of its initial bits. We use the
unnormalised sum over all assignments b,

$$
C(A) = \sum_b F(b) \prod_{i \in A} (-1)^{b_i}.
$$

Pairing each assignment with its complement on one boundary makes
the terms cancel unless A includes an odd number of sites there.
The same argument at the other end, followed by global relabelling,
requires an even number of interior sites. Every set meeting these
conditions occurs for some reader with full access. Take F to be the
parity sign itself and each summand becomes one.

For a four-site path the only possibilities are the pair of endpoints
and all four sites together. A device using the latter reverses its
answer if just one interior bit changes. A device using the former
ignores that intervention. Both can agree on every preparation where
the two interior bits match.

## What the construction assumes

The two-site comparison needs simultaneous access to distant sites
and a common convention for comparing their labels. The general
realisation also assumes a function of all launch bits and access to
a full cycle. Neither proof provides a local communication channel.
A [finite-speed relay](PULSE_RELAY.md) now attains the earliest
possible comparison on a path and reuses its finite wire memory.
The minimum amount of memory remains open.

A symmetric distribution under either boundary flip gives zero mean
signed count. The model supplies a way for a relation to control the
direction of computation within a run. It leaves the origin of a
preferred physical time direction open.

## Verification

[PulseEnds.lean](PulseEnds.lean) proves the visibility bound, two-site
law, tape operation and necessary parity rule. [PulseModes.lean](PulseModes.lean)
proves the converse for full access. The [boundary tests](test_pulse_ends.py)
and [mode tests](test_pulse_modes.py) use the raw exchange update.

```sh
sh atlas/check-pulse-ends.sh
sh atlas/check-pulse-modes.sh
sh atlas/check-tests.sh -p 'test_pulse_*.py'
```
