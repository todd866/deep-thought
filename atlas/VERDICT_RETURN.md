# One preparation for an entire reversible experiment

The [finite test for memory](VERDICT_DEPTH.md) used a fresh copy of
the same blank before each trial. What if the observer lives inside
the system and has no reset switch?

**One initial preparation suffices.** A controller can run the trials
on the same recorder, using only forward inputs and visible readings.
On a passing run it returns to exactly the same hidden blank between
trials. Returning to the first state that *looks* blank can give the
wrong verdict.

Consider the pass/fail recorder required to remember the first answer
through ten appearances of that answer, with unlimited interruptions.
Assume at most 22 recorder states and a fixed permutation for each input.

| One continuous run of the 482 trials | Physical inputs | Recorded errors |
| --- | ---: | ---: |
| Working 21-state recorder | 422,496 | 0 |
| 22-state recorder with a delayed failure | 319,920 | 1 |
| Upper bound for this controller | 508,992 | |

On the working device both recorder and controller return to their
initial states. We read the first completion after preparation. A
snapshot at that instant cannot tell us that the audit has happened.
Preserving evidence of completion is [another memory task](FIRST_VERDICT.md).

## Why the first blank can be misleading

Take four states. States 0 and 3 both display blank. State 1 displays
failure and state 2 displays success. A failure input cycles 0, 1, 3
and back to 0. A success swaps 0 and 2. Each input fixes the remaining
states and silence changes nothing. Prepare state 0.

This recorder keeps the first verdict through one occurrence of that
verdict. But a failure followed by a second failure leaves it at the
other blank, 3. Starting a fresh trial there with a failure gives
blank again, making the healthy recorder look faulty. A third failure
in the original sequence would have taken it back to 0.

## Count visits to blank

Let a block be the whole input word of one trial. Its action F is a
permutation. Score the display after every input in the first copy of
the word. Repeat the word, observing whether each copy **ends** blank.
Count the first copy too if it ends blank. Ignore intermediate blank
readings for the return count.

Each blank state has a next blank along its F cycle. The map taking
each blank to its next blank is itself a permutation. On a cycle this
just deletes the nonblank positions. A visit takes at most D copies
of the word, where D is the recorder state bound.

If there are at most B blank states, count

    L = lcm(1, 2, …, B)

blank visits. The cycle containing the starting blank has a length
that divides L. This returns us to the exact starting state. No
measurement of the hidden state is needed.

The count grows from 1 to 2, 6, 12, 60, 60, 420 as B goes from one
to seven. This is where prime powers enter. Six adds no new factor
because two and three already divide the previous count. L is the
least common multiple covering those possible cycle lengths. We
make no claim of optimality among adaptive experiment designs.

## Why a faulty recorder cannot exploit this argument

It seems circular to use a small number of blank states to certify
a device whose behaviour is precisely what we are trying to establish.

Let r(a) be the occurrence budget of answer a. Assume only the total
capacity bound D = 1 + Σₐ r(a) + s. Use B = s+1. Consider any run
that appears to pass all the scored trials, allowing each trial to
have started at a **different** hidden blank.

The suite contains a trial beginning with r(a) copies of a, for each
answer a. Its r(a) successive states must be distinct. If two were
equal, undoing the shorter prefix would identify a state displaying
a with that trial's blank. Different answers occupy disjoint states.
Together the successful trials account for at least Σₐ r(a) nonblank
states, leaving at most s+1 blanks.

So on any apparently passing run, the return argument was valid at
every trial. All the trials really did start at the original blank.
Conversely a correct device already satisfies the same count from
its uninterrupted trials. The two directions establish equivalence
with the original test, even for candidates with untrusted wiring.

## How the controller keeps its own operations reversible

The executable controller makes a second traversal of the same L
visits. The extra traversal lets it undo its timing work using only
forward inputs to the recorder.

* During the wait for the first blank it advances a counter modulo D
  at the end of each copy. Only the first copy begins with counter
  zero during this wait. The first return takes at most D copies.
* During the corresponding wait in the second traversal it subtracts
  one per copy. When the recorder was restored, the two waits have
  equal length. The counter returns to zero.
* It counts mismatched scored readings and also counts a nonzero
  timing counter at the end of each traversal pair as an error.
  The error modulus exceeds the sum of all trial lengths plus the
  number of trials. Even a faulty recorder can trigger at most one
  scored copy and one timing check per trial, so errors cannot wrap
  away on the first run.

For a fixed new display, the controller update is invertible. At the
start of a word a blank means the visit count just advanced. Otherwise
the preceding position was the end of the same word. This determines
the previous trial and position, then the counter changes to undo.
The recovered input selects the inverse recorder permutation. The
forward path never uses that inverse.

For the numerical example B = 2 and L = 2. Each of 482 words has
length 12 and runs at most 2 × 2 × 22 times. This trades execution
time and controller memory for the ability to reuse one physical
recorder. The controller, its fixed trial list, the initial preparation
and the ability to apply inputs are resources outside the recorder's
22 states. Ordered interactions remain a premise.

## Verification

[Lean](VerdictReturn.lean) proves the first-return map is injective,
the bound on each wait, restoration, the count of possible blanks
from independently started rows, and the equivalence of the serial
audit to the full memory promise. See `one_preparation`, `exact_return`
and `timing`. It assumes a legal suite covering the required prefixes
and permits either one or two traversals. It also supplies reversible
composition rules for a controlled device and translated counters.

The concrete controller, indexing, error counter, trial generation
and numerical durations are [executable checks](verdict_return.py).
The [tests](test_verdict_return.py) compare the audit to a separate
search of admissible histories on all 1,944 three-state machines with
a blank initial display. They also check the two-blank example, the
inverse on every joint state for a small unequal-length tape, and the
larger runs above. The Python implementation is not formally verified.

~~~sh
sh atlas/check-verdict-return.sh
sh atlas/check-tests.sh -p 'test_*verdict*.py'
~~~

[A one-bit question forces a reversible clock](LOOP_AREA.md) considers
the case where the walker returns while the recorder can change. At
minimum capacity the different possible records form a cyclic clock
measuring signed area.
