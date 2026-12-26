# A complete clock record can hide every answer to a repair test

Watch a reversible clock for its entire cycle. See both its phase and
its error flag at every update. Then watch it repeat as often as you
like.

**In one family of 820-state clocks, exactly the same movie is
compatible with all 268,435,456 possible answers to 28 yes-or-no
questions.** Each question asks whether the device will clear the
flag if you flip it just before a particular update.

| Experiment from the same start | Working clock | Clock with one fault |
| --- | --- | --- |
| Watch indefinitely without intervening | Same record | Same record |
| Flip once before any of updates 1–27, then watch indefinitely | Same record | Same record |
| Flip just before update 28 | Clears | Fails immediately |
| Can the clock ever begin a fully protected 28-step trial? | Yes | No |

The example has four observable phases. Each device is a permutation
with one cycle visiting every full configuration. The observer sees
every configuration go by but sees only its flag and phase. The
difference survives even if the observer knows the whole family,
the starting configuration and the cycle length.

This is a finite distinction between two questions about a physical
mechanism. What happens when it is left alone? What would it do if
one specified component were changed while the others stayed fixed?

## The result

Let L ≥ 2 divide N. Begin with a clear flag at the designated blank.
A protected trial displays the right phase and a clear flag through
N updates, for no flip and for every single flip immediately before
one of those updates. Count the initial phase as well. The same
[one-cycle device](REPAIR_ACCESS.md) supplies the base dynamics.
Its state count is twice the [minimum hidden capacity](REPAIR_ENTRY.md)
for starting after a mismatch.

For every subset S of the N timings there is a different permutation
on exactly that space. All the permutations give the same passive
flag and phase sequence from the blank. A single flip before update
i+1, with 0 ≤ i < N, fails on that update exactly when i belongs to S.
After that intervention the entire subsequent passive record depends
only on i and that one answer.

Only the empty subset yields a protected clock. A nonempty subset
eliminates every possible fully protected start, including ones away
from the designated blank. There are exactly 2^N distinct permutations
in the constructed family. This count says nothing about how often
any would occur in nature. With a uniform distribution over this
family the record leaves N bits of uncertainty about the response
profile.

## The physical distinction held fixed

The visible bit is an error flag. The hidden register stores a reduced
history. A physical flip toggles the flag and leaves that register
unchanged. We use this same intervention for every device.

For each i choose two hidden states.

* The first records i clean updates from the blank.
* The second records a flip at its first update followed by clean
  updates, for a total of i updates if i is positive and N otherwise.

The second word survives the reduction rule because it starts with
one, while the removed word starts with zero. The two states display
the same phase. At i = 0 this uses the complete-lap condition. The
pair for zero uses depth N so that it cannot share a state with any
other pair.

A flip on the first register is a legal first disturbance. In the
base construction, a mismatch on the second register has no corrected
destination. Its history already contains a flip. This last fact uses
how we built the gate. The task itself makes no demand about a second
disturbance.

For each selected pair, exchange its two **mismatched** configurations
and leave all clear configurations fixed. Call the resulting permutation
P. The new autonomous law is the conjugate of U by P. It has the same
cycle structure. Every passive trajectory is relabelled by P, which
preserves the displayed phase and flag. The blank itself stays fixed
under this relabelling.

The critical experimental choice is that the laboratory flip still
preserves the physical register. If we also relabelled the flip, we
would have changed only the names of the states and all experiments
would agree. Holding the intervention fixed makes the models
operationally distinct.

There is also no alternative place to hide a working start. Every
clear-to-clear transition of the base device increases stored length
by one. Length cannot exceed N. Thus N clean updates from a clear
state require starting at length zero, the unique blank. The same
clear trajectories persist in every conjugate.

## What an adaptive observer can learn

In the base coordinates, a physical toggle changes the flag and
applies the selected pair exchange to the register. A state belongs
to at most one pair. Even granting an auditor the freedom to pick any
register and read back the exact post-toggle register in those
coordinates, each query can test at most one choice. Between queries
the dynamics and the output map in those coordinates are common to
the family.

Run a deterministic auditor on the good device. If it accepts after
fewer than N queries, some pair was untouched. Switch only that pair.
Every answer along the same decision path remains unchanged. The
auditor then accepts a device that fails. This proves the lower bound
even when later tests depend on previous answers.

**N physical flips suffice without an external reset.** For each
timing, start at the blank, wait the prescribed number of updates
and flip. Stop on a visible failure. After a pass, the one-cycle
base law gives a known delay back to the blank. The same delay works
in every variant that passed that probe. Repeat for the next timing.
Here an external observer keeps the schedule. A
[reversible controller](REPAIR_OBSERVER.md) can take over that job
using the flag alone. Waiting time, memory and preparation are
separate resources from the flip count.

The guarantee concerns exact certification within this family. It
does not cover access to the wiring, arbitrary interventions on
multiple hidden coordinates or direct observation of the physical
register. It also does not assert that a finite experiment identifies
every possible clock mechanism.

## Verification

[RepairProbes.lean](RepairProbes.lean) proves the conjugacy, response
profiles, absence of alternative starts, adaptive query bound and
common return after a passing probe. The [executable experiment](repair_probes.py)
builds a selected profile and runs the audit using only a physical
toggle and visible readings. The [tests](test_repair_probes.py) check
all profiles and complete-lap periods through N = 6, then the working
device, each single fault and selected compound faults at N = 28.
The 28-step family size follows from the general proof.

~~~sh
sh atlas/check-repair-probes.sh
sh atlas/check-tests.sh -p 'test_repair_*.py'
~~~
