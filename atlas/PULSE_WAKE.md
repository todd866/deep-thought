# Can a reversible system switch on for the first time?

**A local signal can have a first moment even when the complete history
has no first moment.** On a semi-infinite chain, one change to an older
bit leaves the entire present layer untouched. In the resulting history
a reader at the end of the chain is off throughout the past, switches on
at step six and stays on forever. A moving pulse carries the age of the
preparation away from the reader.

This is an exact solution of the [exchange rule](EXCHANGE_PULSE.md).
It needs an infinite prepared background. It also starts with a
reversible update law and its integer ordering. The switch explains the
onset of a local record within that order. The origin of the order is
still open.

## Two histories with the same present

Number the edges of a ray 0, 1, 2, … from the end. Each stores the older
and current symbol, each a bit or a blank. Choose any current bits b,
with the first two equal. In the control every older bit is opposite
its current bit. The whole chain alternates forever. In the second
preparation change only the older bit at edge 0 so it equals its current
bit. These are two initial conditions for the same law. No outside hand
edits the trajectory as it runs.

The reader tests two things. Are both edges 0 and 1 showing opposite
nonblank bits across their two layers? If so, do their current bits
differ from each other? Only two yeses turn it on. The reader needs no
distance labels or step counter.

Here is the second preparation when both current bits start at 0.
Each pair shows older then current. A dot means blank.

| Step | Edge 0 | Edge 1 | Reader |
| ---: | :---: | :---: | :---: |
| 0 | 00 | 10 | off |
| 1 | 0. | 01 | off |
| 2 | .1 | 11 | off |
| 3 | 11 | 1. | off |
| 4 | 10 | .0 | off |
| 5 | 01 | 00 | off |
| 6 | 10 | 01 | on |
| 7 | 01 | 10 | on |

From step 6 both alternate with opposite phases. In the control they
remain in phase. The lasting difference is a relationship between two
changing signals.

## What the network must supply

Call edges neighbours when they share a vertex. Start with any nonempty
set of changed edges (seeds), all other older bits opposite their current
bits. Suppose every edge has an endpoint and lies a finite neighbour
distance d from a seed. The precise travelling solution has three features.

* The only current blank at each edge occurs at step 2d + 1.
* From step 2d + 4 its pair alternates forever. Seed bits keep their
  original alternating phase and all other bits reverse theirs.
* The solution works for **every** step exactly when each edge has a
  neighbour at distance d + 1.

Why must the pulse continue? After a blank, an edge returns to two
equal bits. A blank one layer farther out blocks it from flashing
again and restores alternation. If it has no outward neighbour, it
flashes again. The first such failure, at the smallest terminal
distance d, happens at step 2d + 4. This rules out the prescribed
travelling solution on any nonempty finite graph. An infinite graph
with a dead end can fail too. The criterion concerns this specific
waveform. It does not classify every possible switch.

## Which way does it turn on?

Swapping the two layers reverses the dynamics and leaves the reader
unchanged. At the preparation this swaps the visible bits to their
opposites everywhere except the seeds. Consequently the seed and its
first neighbour agree in exactly one of the two preparations related by
time reversal. The reader turns on six steps out in that direction and
stays off throughout the other half of the history. Choosing unequal
bits at the two sites reverses the direction.

On the ray, step zero has no blanks. At positive step 2k + 1 the current
blank is at edge k. At step 2k + 2 the older blank is there instead.
So even across arbitrary choices of the initial phases, equal full states
on the forward branch imply equal ages. Knowing the branch matters.
The local display alone eventually says only “on”.

## What the switch can do

Use the reader to apply one step of any supplied reversible program P
when lit and the identity otherwise. The joint rule is invertible.
Recover the preceding exchange state first, read its flag and undo
the selected program step. After n updates from the equal-bit preparation
the program has advanced max(0, n − 6) times. The flag lights at state 6
and the first completed program step is at state 7.

With the [two-lane tape](EXCHANGE_ROTOR.md), the head has crossed that
many cells and exchanged the two lanes at each. The source gates a
writer supplied with its own tape. It neither creates blank storage nor
derives a thermodynamic cost.

The [finite-preparation obstruction](LOCAL_REPLAY.md) still applies.
Although the two initial states differ in only one bit, every unseeded
edge must initially alternate. For example, if the older bits are
independent fair bits given the current layer, prescribing that relation
on m exterior edges has probability 2⁻ᵐ. Arbitrary spatial phases can
coexist with exact temporal preparation. Whether the latter can emerge
from less restrictive conditions remains the important physical question.

## Verification

[Lean source](PulseWake.lean) proves the orbit criterion, first echo,
time reversal, one-switch history, age separation, control, single edit
and program and tape formulas. The [finite checks](test_pulse_wake.py)
apply the original exchange step directly. Run from the repository root.

```sh
sh atlas/check-pulse-wake.sh
sh atlas/check-tests.sh -p test_pulse_wake.py
```
