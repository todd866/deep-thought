# A clock trace and a reversible program

Arrange n distinct labels around a ring, one per position. A permutation
p sends each label to its position. Rotate the ring one place each tick.
A yes/no probe asks whether label x is at position zero. The starting
arrangement can be any permutation. Probing leaves it unchanged.

## What survives a complete history?

Follow one fixed x. A flash identifies its phase, and every later flash
is predictable. Even a complete trace leaves exactly (n−1)! possible
arrangements. Subtract the position of x from every position. The result
is a layout fixing x at zero. This gives an invertible change of variables

    arrangement ↔ (phase, relative layout).

Under ordinary rotation the layout stays fixed. Now allow any chosen
permutation of the layouts on each tick, using the same permutation
repeatedly. The joint dynamics are reversible. The phase advances by one
and the layout executes that permutation. The whole trace at x is identical
to ordinary rotation. Other labels can reveal the intervening computation.
For n = 6 the clock can accompany any reversible update of 120 states.
The update is supplied, and the count does not price its implementation.

## What if the label will be chosen later?

Return to ordinary rotation. Encode the initial arrangement once, with
no later access to the ring. Require an exact answer for any label and
any of the first k ticks, including tick zero, for 0 ≤ k ≤ n.

| Ticks available for a query | Records required for six labels |
|---:|---:|
| 0 | 1 |
| 1 | 6 |
| 2 | 30 |
| 3 | 120 |
| 4 | 360 |
| 5 | 720 |
| 6 | 720 |

The exact minimum is n!/(n−k)!. Each tick interrogates a different
starting position. Record the ordered list of their occupants. Every
such list of distinct labels extends to a permutation, and any two
different lists disagree on a binary question. This proof also applies
to any k distinct watched positions.

If the record must update itself and answer only the current question
at every tick, it already needs n! states. Two arrangements with the
same code would remain indistinguishable under every subsequent update.
Waiting until each label hits zero recovers the entire permutation.
Storing the permutation attains the bound reversibly. This lower bound
uses ordinary rotation, not arbitrary interventions in the layout.

The two tasks differ in when the input is selected. A fixed trace can
leave a large memory invisible while an exact predictor for future
choices must preserve it. The lower bound counts possible record values.
No distribution, erasure protocol, irreversibility or heat flow is assumed.

[Lean](ProgramClock.lean) checks the encoding and counting arguments,
rotation, trace equivalence, layout decomposition and hidden update.
Run atlas/check-program-clock.sh and python3 -B atlas/test_program_clock.py.
The tests enumerate every starting permutation through n = 6.
