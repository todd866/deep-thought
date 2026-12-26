# How long can a reversible device keep its first answer?

The [clock auditor](REPAIR_OBSERVER.md) could report a pass or a failure.
Someone still had to read the first verdict at the right moment. Give
the auditor a second reversible register and let both keep running.
What must the register remember?

**A minimum recorder has a hidden clock. It counts how often the first
answer has come back.** An arbitrarily long silence costs it nothing.
Neither does hearing the opposite answer, even a million times.

For example, suppose the first verdict is failure. The display must
keep saying failure through ten occurrences of failure, counting the
first one. Make the same promise for a first verdict of success.
There is no deadline measured in device updates.

* Exactly 21 states suffice. One is blank, ten display failure and
  ten display success.
* Every minimum recorder advances through the ten hidden positions
  for its first verdict in order. Every other input leaves that
  position fixed. The eleventh matching verdict forces a blank.
* **41 short trials certify this promise for streams of arbitrary
  length**, provided the recorder has only 21 states and each input
  acts by a permutation. A 22-state recorder can pass every trial and
  forget the first answer on an allowed stream.

## The experiment

Use a finite alphabet of verdicts and one additional input for
silence. The display depends only on the recorder state. Each input
selects a fixed permutation of the recorder. Start at a designated
blank. All initial silences must leave the display blank. After the
first verdict a the display must show a at every prefix in which a
has occurred at most r(a) times. All budgets are positive integers.
There is no bound on other inputs. The promise ends at the next a.

This is a requirement to remember the first answer. A request to
[keep updating to the latest answer](OVERWRITE.md) imposes a different
memory cost. An observer that can simply set a blank cell to the
first answer and ignore all later inputs could use three states for two
verdicts. That operation merges states and fails the permutation test.

## What a finite set of observations can establish

Each trial starts from a fresh blank. Check the initial display and
one silent step. For each verdict a, present r(a) copies of a. Insert
one different input c immediately after the jth copy, trying every
position j from 1 through r(a) and every possible c, including silence.
Inspect the display at **every** step. Inserting after the last copy
also checks the uninterrupted run.

With m verdicts the suite has 1 + m Σₐ r(a) trials. For two verdicts
and a budget of ten each, the longest trial has eleven inputs. The
suite assumes preparations can be repeated for testing. The deployed
recorder runs without a reset.

### Why this works

Call the state reached after j copies of a the jth position for a.
Positions 1 through r(a) must be distinct. If two coincided, undoing
the shorter run would identify the blank with a state already showing
a. Positions for different verdicts have different displays. This
proves the lower bound of **1 + Σₐ r(a)** states even from the short
trials alone.

At equality those positions and the blank exhaust the state space.
Under input a the blank needs a predecessor. All positions for other
verdicts must keep displaying their own verdict after an inserted a.
The blank and all earlier a positions already have specified nonblank
successors. Only the last a position can lead back to blank.

Now insert c at the jth position for a. It must land somewhere among
the a positions. If it advances to a later position, continuing with
a would expose a blank before the trial ends. A backward move is also
impossible. The first position has nowhere earlier to go, and once
all earlier positions are fixed, injectivity excludes them as targets.
Thus c fixes every a position. Silence fixes the sole blank as well.

This argument determines every transition up to renaming the states.
Conversely, cycling each verdict through its own positions and the
shared blank, while fixing the other positions, gives permutations
that work on arbitrary allowed streams. The first answer persists
because the register changes in a very specific way behind its
unchanging display.

### One extra state defeats the inference

For a budget of one each, take four states numbered 0 through 3.
Display blank, pass, fail, fail respectively. Silence does nothing.
A failure swaps 0 and 2. A pass advances one place modulo four.

| Inputs from blank | Internal states | Visible record after each input |
| --- | --- | --- |
| fail, pass | 2, 3 | fail, fail |
| fail, pass, pass | 2, 3, 0 | fail, fail, blank |

The second pass erases the displayed failure, even though there has
only been one failure. The extra state let the first pass change the
mechanism without changing the answer. Lean checks this counterexample.
The executable family gives the same discrepancy at every tested
budget, including ten. For ten, the failing word is ten failures
followed by two passes.

## Back to the running clock

The [28-probe audit](REPAIR_OBSERVER.md) with the wrapping counter
returns to its exact prepared state after 14,758 updates on the
healthy device. Sample the verdict **after** each transition. There
is one pass per lap. The 21-state recorder therefore displays that
first pass for 147,580 consecutive updates. The eleventh pass restores
the blank. On the next lap a pass writes the answer again.

This extends the visible lifetime without an external stop signal.
It does not create an irreversible write. Even the joint update is a
permutation. The inverse reads the current source state, undoes the
corresponding recorder permutation, then reverses the source. A source
with different recurrence times could give a different duration for
the same recorder. A bound on elapsed seconds would need a relation
between these events and a physical clock.

## Evidence

[Lean](FirstVerdict.lean) formalises the universal stream promise,
the finite tests, the bound, its realisation, the unique transition
law at equality, the four-state counterexample and reversible coupling.
The [executable model](first_verdict.py) also searches the finite graph
of input histories for a shortest violation. The [tests](test_first_verdict.py)
compare that search to the short trials for all 5,832 three-state
machines with two verdicts, a fixed initial state and every possible
readout. Exactly two pass, related by exchanging the two nonblank
state names. The numerical audit uses the executable clock and checks
twelve complete laps.

~~~sh
sh atlas/check-first-verdict.sh
sh atlas/check-tests.sh -p 'test_first_verdict.py'
~~~

[How long can a recorder hide a failure?](VERDICT_DEPTH.md) gives the
sharp replacement for the short trials when the device may have spare
states. At 22 states two interruptions suffice. With no upper bound
on hidden capacity, no fixed finite suite settles the question.
