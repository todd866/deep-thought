# Executing the two commands one operation at a time

[Autonomous tick](AUTONOMOUS_TICK.md) selects its own tick and pause at
command boundaries. This implementation also selects each elementary
operation from the current state. It makes the sequencing cost explicit.

For positive observation depth, equal counts of the two single letters
force equal command lengths L. Add an instruction position with L+1
values. The full state is phase, controller bit and instruction position.
The implementation has 2N(L+1) states. No minimality is claimed for the
instruction position.

At position j > 0, apply the letter at zero-based position j−1 of the
command selected by the bit, then decrement j. This right-to-left order
matches function composition. At position zero, flip the bit if the phase
is zero, then return to position L. The instruction position advances
independently. Given the new position, one knows which inverse to use.
The bit stays fixed during the L arithmetic operations. The feedback
operation is its own inverse.

## Two periods under one law

Take N = 15, multiplier 4 and depth 2. The test construction yields
these words in written composition order.

    tick    ABBBBABBAAAAAAA
    pause   BABBABBBAAAAAAA

The first adds 9 and the second acts as the identity. Both commands
require 16 elementary updates including feedback. Start at phase 9 and
the first instruction of the chosen command.

| Initial bit | Command-boundary behaviour | First full return |
| ---: | --- | ---: |
| 1 | Five ticks, then one pause, cyclically | 96 updates |
| 0 | Always pauses | 16 updates |

Only whole instruction cycles can return to the initial position. The
boundary rule then gives these periods. The paused branch can move
inside the command. Its phase is stationary only at boundaries.

Even an observer counting the feedback instruction F as a third symbol
gets identical cumulative subsequence counts through depth two at every
boundary. Reversing a word reverses each counted pattern. Appending F
to both preserves agreement, as does concatenating matching blocks.
This argument records the occurrence of F, not whether the bit flipped.
Intermediate letter sampling, instrumenting that decision or reading
the register can distinguish the two runs.

[TickMachine.lean](TickMachine.lean) checks the permutation when the
multiplier is a unit, equal command lengths and agreement of all complete
instruction cycles with the autonomous controller. The three-symbol
archive argument and period multiplication are on paper. The tests
implement an increasing position instead of a countdown, related by
j = L − position. They check inversion, the command map, active period
and matching archives including F.

The construction assumes an elementary successor relation. The program
counter is a cyclic clock. This explains how a second rhythm can be
generated within that model, without deriving a first temporal order.

Run atlas/check-tick-machine.sh and python3 -B atlas/test_tick_machine.py.
