# When does a corrected error come back?

Flip a device's display just before its first update. The display
corrects itself immediately and stays correct for 28 updates. Leave it
alone. **At update 29 the error must return** if the device uses the
smallest reversible memory that can hide one flip anywhere in those
28 updates.

Two devices may look equally reliable for the whole test. Observing
one more update can rule out an entire class of explanations for
how they do it. Passing that extra test cannot identify the mechanism
uniquely.

## What the device can use

The visible bit measures disagreement with a reference. Zero means
correct. The initial bit is zero and the hidden register starts at a
fixed blank. An external disturbance can flip the bit immediately
before each update. The device applies the **same permutation** of
the bit and register every time. It has no separate indication of
whether a disturbance occurred, external clock, reset or waste port.
All other memory must be counted in the register.

Require a zero display after **every** one of T updates for every
schedule of at most r flips. The exact minimum number of hidden states is

$$
M(T,r)=\sum_{j=0}^{\min(r,T)}\binom{T}{j}.
$$

| Allowed flips in 28 updates | Hidden states | Bits to index them |
| ---: | ---: | ---: |
| 0 | 1 | 0 |
| 1 | 29 | 5 |
| 2 | 407 | 9 |
| 3 | 3,683 | 12 |
| 28 | 268,435,456 | 28 |

The equality result concerns states. Five unrestricted binary cells
offer 32 states. The three extra states can matter.

[Give the device a periodic clock](REPAIR_CLOCK.md) and the clock can
share storage with the archive. At capacity a single returning bit
can reveal whether any flip occurred during the first clock cycle.

## Why timing survives

From the final state, run the permutation backwards once. Its input
reveals the last disturbance because the preceding corrected bit was
zero. It also reveals the preceding hidden state. Repeat to read the
whole schedule backwards. Different schedules must end in different
hidden states. Counting schedules gives the lower bound.

To attain it, store the ages of the flips, with age zero the newest.
Rotate the visible bit into the youngest position, increase the stored
ages by one and rotate the oldest position onto the display. On pairs
where the total number of ones exceeds r, do nothing. Rotation
preserves that total, so this defines an invertible update on the
whole state space. Starting blank, no flip reaches the display during
the protected window. The implementation uses sparse age masks as
names for the states. It does not claim a bit-optimal circuit.

## Why every minimum design gives the same next answer

Suppose the register has exactly M states and r is smaller than T.
Every register state then occurs at the end of a successful run. Let
P take one inverse step from a correct display and retain the hidden
part. For every h, applying P exactly T times leads to the blank b.
It follows that P fixes b, since applying P once more gives both P(b)
and b. The bit read backwards at b must be zero. Otherwise the
blank's history would contain T flips. A clean step therefore fixes
the blank even though we never required this.

Each hidden state now has a unique name given by its T most recent
disturbances. Applying P deletes the newest entry and pads the oldest
end with zero. This determines the next display for a clean update.

* If the oldest entry is zero, shift the history and append a zero.
  That schedule is allowed. Its final state has the current state as
  its predecessor, so the display stays correct.
* If the oldest entry is one, no corrected state can have this
  predecessor. Every inverse step pads with zero. The next display
  must show a mismatch.

This fixes the first output beyond the guarantee. It leaves freedom
in how the device evolves after a failure. With a single isolated
flip and a clean start, idle steps before the flip leave the blank
unchanged. The mismatch thus returns exactly T updates after the flip.

## Which assumption carries the arrow?

**Allow every schedule.** At T = r = 1, the map taking (bit, h) to
(h, 1 − bit) with blank zero protects both inputs. The next clean
output is the complement of the original flip. The counting bound
still holds, but the polarity of the echo is no longer forced.

**Give the register one more state.** A one-flip device built for
29 steps has 30 hidden states. It passes the 28-step specification
and stays correct on step 29. The timing prediction requires exact
capacity.

**Give the device an endless prepared tape.** Insert the visible bit
between positions 0 and 1 of a two-sided tape. Shift everything one
place to the right. Cell 0 supplies the new display and the former
display moves into cell 1. With a blank tape this single permutation
protects every finite horizon, for any number of flips. No finite
register can do that even for one flip, since M(T,1) = T + 1.

The tape's unused half supplies fresh zeros. Reverse the motion and
the stored disturbances come back. The construction assumes an
order of updates and a prepared boundary. It gives a mechanism for
persistent visible correction without destroying the history. It
does not derive the initial preparation, elapsed physical time,
heat production or a cosmological arrow.

## A moving reference

The [reversible wire reader](WIRE_REVERSIBLE.md) preserves a flag's
disagreement with its moving reference. The executable example advances
that reader, compares its flag to the full wire history, applies the
repair permutation to the disagreement and converts back. The inverse
undoes these steps with the same externally supplied flip. The example
has access to the whole reference. It makes no improvement to the
wire's local sensing bound. The 28-step protection horizon can be
chosen independently of the number of wire slots.

## Verification

[RepairArchive.lean](RepairArchive.lean) proves recovery, the lower
bound and attainment, the minimum-store prediction (`echo`), the finite
obstruction and the two-sided tape construction. The [Python model](repair_archive.py)
implements the rotation and wire example. The [tests](test_repair_archive.py)
check the rotation through seven steps and separately enumerate every
permutation at two small capacities with a fixed blank. All 12 qualifying
gates at (2, 1) and all 144 at (3, 1) give the predicted output.
Only two of four at (1, 1) do.

~~~sh
sh atlas/check-repair-archive.sh
sh atlas/check-tests.sh -p 'test_repair_archive.py'
~~~
