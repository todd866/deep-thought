# When the wire remembers

Give three computers the same reversible clock, program and initial
program state. Let their connecting wires differ only in what they
contain at the start. In one computer the clock drives six forward
steps. In another it drives four. In the third it drives six backwards.

**The wires return to their respective initial contents after every
pair of clock cycles. The same difference in computation then recurs,
with exactly the same clock history in all three runs.**

This is a construction in the [exchange model](PULSE_ENDS.md). It
separates two questions. How soon can the machine learn the relationship
between the ends? What physical state determines how it uses that
relationship?

## How soon can the ends be compared?

Number the sites of a path from 0 to D, with D ≥ 1. A site holds the
older and current symbols of the clock, each a bit or a blank. At launch
the current bits are arbitrary. Site 0 repeats its bit and the others
alternate. The desired first reading is +1 if the endpoint bits agree
and −1 otherwise.

Suppose each site initially has access only to its own bit and fixed
resources independent of the other bits. One update can use information
from at most one site away. At site c after t updates, a correct answer
for every launch requires

    t ≥ c    and    t ≥ D − c.

Otherwise change just the invisible endpoint. The answer must change,
yet every observation at c through that time stays the same. Unlimited
local memory and irreversible updates cannot improve the bound.

The earliest possible time is therefore **r = ⌈D/2⌉ updates**. A reversible
machine attains it. Place the reader at r. The near signal moves r sites.
The far signal moves D − r sites, waiting once at the start when D is odd.
The two observations used at the first reading were made at the same
launch instant. Neither was available to the other end then.

## How the wires work

The clock has period N = 4(2D + 3). Give each end a loop of N slots.
A slot holds either no packet or a packet carrying both symbols from
one site. A packet containing a blank symbol is still a packet.

At every update each sender inspects its current pair of symbols q.
It swaps an empty returning slot with a packet carrying q, leaving any
different packet intact. All slots advance one hop. The clock takes one
step under its own rule. The reader compares the two arriving packets
without consuming them. There is no cycle counter or instruction to
switch from sending to clearing.

The loops fold back and forth along the path. Four round trips of
2D + 3 hops each close a loop, with spare hops spent waiting. The
reader taps one designated slot on each loop. Other passes through
the same physical site have their own slots. The length and wiring
are supplied as part of the machine.

The comparison gives zero unless the near pair repeats a bit and the
far pair alternates between two bits. It then gives +1 for equal current
bits and −1 otherwise. Each nonzero reading advances a supplied
reversible operation P or its inverse. This counts each sample once.
The [earlier direct coupling](PULSE_ENDS.md#a-comparison-that-drives-memory)
counted the samples on both sides of a transition.

## What lets the machine reuse memory?

Start with empty wires. The first N emissions carry the observations.
N updates later each packet returns to its sender. If the sender sees
the same pair again, the same swap restores the empty slot. An unmatched
packet stays. Thus **both wires are empty after 2N updates if and only
if the endpoint observations agree term by term across the two blocks.**
The criterion applies even without assuming the full clock repeats.
It concerns these two blocks. Further reuse requires further agreement.

For the prepared periodic clock every slot, even an initially occupied
one, returns to its starting value after 2N steps. Each undergoes the
same swap twice. A blank start gives a block of N delayed observations
and a block of N empty arrivals, repeating. No information is thrown
away at the tap. The program can still advance while the clock and
wires return.

## An intervention on memory

Keep the launch fixed. In the near wire, preload the first returning
slot with the bitwise complement of the launch pair. That packet differs
from the arriving pair, so the swap leaves it in place. Its comparison
has the opposite sign on the first pass. On the second pass the far
packet is absent. The near packet returns ready to do the same again.

| Initial wire contents | D = 1 | D ≥ 2 |
| --- | ---: | ---: |
| Empty | +2 | +6 |
| First near slot marked | 0 | +4 |
| All near slots marked for their corresponding observations | −2 | −6 |

The table gives net exponents of P per 2N updates for initially equal
ends. Unequal ends negate the entries. Zero means that the program
returns to its starting state after the block. It can move within it.
A finite-order P may conceal different counts. The
[tape writer](EXCHANGE_ROTOR.md) makes them visible as displacements.

The first mark needs only the local launch pair. Marking every slot
uses advance knowledge of the near observation sequence. The exact
rule for any chosen set of marks is to negate those samples in the
sum. Preparing this pattern is an additional resource. It cannot be
used to bypass the latency bound for locally initialised readers.

A [passing binary signal](PULSE_TRAIN.md) can now write these marks
from empty wires. A pulse on the second lap can also suppress a command
instead of reversing it.

## What is reversible?

The joint update has an inverse on arbitrary wire contents. Undo the
program move using the packets at the tap, reverse the clock step,
shift the wires back and repeat the local swaps with the recovered
symbols. Flipping just the clock leaves packets in flight. Even one
emission followed by a change of the clock and another forward update
does not restore empty wires.

These results establish a local way to carry a sign and reuse memory.
They assume a prepared clock, named ends, comparable labels and a
particular wiring. The locality proof covers the source, the relay
and its readout. An arbitrary operation P need not itself have a local
or cheap physical implementation. There is no energy estimate, claim
of minimum wire storage or preferred direction of physical time.

## Verification

* [PulseRelay.lean](PulseRelay.lean) proves transport, invertibility,
  the exact reuse criterion, repeated computation and tape motion.
* [PulseSpeed.lean](PulseSpeed.lean) proves the causal lower bound,
  the folded layout, nearest-neighbour dependence and attainment.
* [PulseMarks.lean](PulseMarks.lean) proves how the initial wire
  contents select the operation for every subsequent pair of cycles.
* [Raw simulations](test_pulse_relay.py) compare trajectories and
  exercise mismatched returns, dirty slots, short chains and both
  layout parities.

```sh
sh atlas/check-pulse-relay.sh
sh atlas/check-pulse-speed.sh
sh atlas/check-pulse-marks.sh
sh atlas/check-tests.sh -p 'test_pulse_*.py'
```
