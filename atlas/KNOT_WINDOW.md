# A lasting memory whose display keeps changing

A reader watches a reversible system from the start. An observer who
arrives arbitrarily late can recover the original bit by looking at the
reader's display three times. With enough room for **one more internal
state**, the same display can also carry a second, arbitrarily long
message in the timing of its departures from that original bit.

This works on the [reversible tree](RECORD_KNOT.md) without a separately
prepared trigger. The reader starts blank. It keeps interacting with
the tree. The late observer sees only the display.

## A concrete case

Require at most one incorrect reading in every ten consecutive readings.
Count time zero as the first display of the blank register.

| Number of register states | What the reader can do |
|---:|---|
| 10 or fewer | Cannot guarantee the error bound for all signals |
| 11 | Can meet the bound. The first bit fixes the entire display history |
| 12 | Can meet the bound and carry any second binary message |

For the 12-state construction let the original bit be one. The initial
display is zero. It may return to zero at any chosen steps separated
by at least ten. For example, these two histories differ in a message
read at steps 10, 20 and 30.

| Requested message | Steps showing zero through step 30 | Majority of any three consecutive readings |
|---|---|---|
| 101 | 0, 10, 30 | 1 |
| 011 | 0, 20, 30 | 1 |

A reader of the second message needs the sampling convention and the
phase. A reader of the original bit needs neither. Here the cost is one
extra *configuration*. Both devices fit in four binary cells.

## What is being optimised?

Let H ≥ 3. The source starts with matched fields (x,x) and the target is
the initial root bit. At every step the two consecutive source readings
i and j at the root determine a permutation Uᵢⱼ of a finite register.
The register has one fixed blank and a fixed binary display D that sees
only the register. It never alters the source. Inverting the tree step
recovers the transition and lets us undo the register update. No fresh
blank or external write command arrives.

We require the guarantee on **every** matched preparation, with at
most one error in **every** window of H readings. Any fixed finite
warm-up is allowed. This is stronger than a small average error under a
probability distribution. The departures are intentional properties of
the device. The theorem gives no protection against additional noise.

Every binary signal occurs at the root of some initial field, by
[the shell construction](KNOT_REGISTER.md). A warm-up cannot hide a
bad prefix. Hold the first input constant until its permutation returns
the register to blank beyond the warm-up, then present that prefix.
The entire extended signal is again realised by an initial tree field.
Thus the guarantee holds from the beginning.

## The exact minimum forces a clock

Write c for the answer at blank and b for its opposite.

1. **The two pasts stay distinct.** At a given current input, a register
   state reached from initial b cannot also be reached from initial c.
   Give the two histories the same continuation. The next three displays
   would have to have opposite majorities.
2. **There must be at least H+1 states.** A constant b input starts
   with a wrong display. Its first H register states are distinct.
   Otherwise reversing the repeated permutation gives a return to blank
   in fewer than H steps. All H possibilities can be carried to either
   current input. At least one further state is needed for the other
   initial bit.
3. **At equality, one branch always answers correctly.** At each
   current input there is just one state reachable from initial c.
   Repeating that input leaves this state fixed, so it must display c.
   The two such states are distinct. The one at current c is blank,
   and blank at current b belongs to the other branch.
4. **Every error slot is used.** Run all H possible initial-b states
   at one current input along a common future. Permutations keep them
   distinct. At every step at least one must display c, since two states
   display c and only one lies outside the H trajectories. Over H steps
   there are at least H errors across these trajectories and at most one
   per trajectory. Each trajectory therefore makes exactly one error in
   every H-step window. Starting from blank, errors occur precisely at
   times 0, H, 2H, and so on.

The proof goes beyond the display. After a change of state names for
each current input, **all four transitions are the same permutation**,
one fixed state and an H-cycle. Two arrivals at the same input and
register state must have the same cycle phase, because an identical
continuation must give the same next departure. This identifies the
phase on every occupied state. The result leaves no spare state in
which to store another distinction about the incoming history.

For attainment use a fixed idle state and an H-cycle. At input zero
use those names directly. At input one exchange idle with phase zero.
Undo the old naming, turn the cycle one step and apply the new naming.
The display reads zero on idle and phase zero, and one elsewhere. This
proves the minimum and gives a device at every H.

## A single waiting state changes the result

Add one state outside the cycle. Keep the same input-dependent naming
and give the waiting state display one. After advancing the cycle,
exchange the waiting state and phase zero if the new input is one.
The exchange is its own inverse. From phase zero the next H−1 steps
are protected because the moving phase cannot yet encounter that
exchange.

At the first eligible return the input can allow the return or put
the phase into waiting. While waiting the input can hold it there or
release it. This realises **every** schedule containing step zero with
gaps of at least H, including a schedule with no more departures.
The same device works for all schedules. Only the initial tree field
changes. On the branch starting at zero the display stays zero.

Choosing returns at a subset of H, 2H, 3H, … transmits an arbitrary
bit at each such position. This gives an achievable rate. We make no
claim about optimal variable-length coding. The minimum-state theorem
rules out even this simple second stream with H+1 states, so H+2 is
sharp for the combined requirement.

The tree supplies the message through its initial conditions. The
register does not generate that information, hold an infinite string
by itself or establish the physical origin of a clock. The result
concerns what can pass through the display while a reliable memory is
maintained. In particular, a stable answer can coexist with completely
different temporal patterns on the very same observable.

## Checks

- [KnotWindow.lean](KnotWindow.lean) proves the lower bound, equality
  classification, forced cadence and construction. Its
  [audit](check-knot-window.sh) checks 39 theorems.
- [KnotSchedule.lean](KnotSchedule.lean) proves the waiting construction,
  exact schedule characterisation, cost of an additional stream and
  three-reading recovery. Its [audit](check-knot-schedule.sh) checks
  17 theorems.
- [Finite reader checks](test_knot_window.py) enumerate three-state and
  four-state candidates for H=3, pruning by necessary short histories
  before exploring the remaining finite state graphs. All 24 valid
  labelled four-state readers with blank zero match the classification.
  [Schedule checks](test_knot_schedule.py) compare all ten-symbol words
  starting at one with the allowed patterns for H from 3 to 7.

[Can the reader tell which way a film runs?](KNOT_ARROW.md) compares a
known start with a stationary phase and two equally frequent signals.
