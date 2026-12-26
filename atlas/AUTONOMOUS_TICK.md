# One hidden bit lets a reversible counter pause and restart

The [silent counter](SILENT_COUNTER.md) accepted an externally chosen
sequence of ticks and pauses. Here a single reversible update chooses
the command from the current state. There is no schedule input.

## A necessary distinction

If a deterministic system has only its displayed phase as state, a
pause is a fixed point. In a reversible system it cannot be entered
from any other state. More generally, suppose a reading stays unchanged
through m updates and changes on the next one. Then the internal states
at these m+1 readings must all differ. Otherwise determinism would repeat
the earlier behaviour at the point of departure. This lower bound does
not require reversibility.

For a one-update pause followed by departure, at least two internal
values are necessary at the repeated reading. One bit suffices.

## Reversible feedback

Use a phase x modulo N and bit b. Fix a nonzero tick size z. Each update
uses the current bit to select a command and then tests the resulting
phase y.

    y = x + b z
    new bit = b XOR [y = 0]

To undo the update, use y to undo the bit flip and then subtract b z.
Both operations are permutations. No overwrite or erasure is required.

Let P be the additive order of z. From (0,1) there are P ticks, a return
to (0,0), then one pause restoring (0,1). The least joint period is P+1.
For example N = 15 and z = 9 give the following cycle.

| Update | Phase | Bit | Next command |
| ---: | ---: | ---: | --- |
| 0 | 0 | 1 | Tick |
| 1 | 9 | 1 | Tick |
| 2 | 3 | 1 | Tick |
| 3 | 12 | 1 | Tick |
| 4 | 6 | 1 | Tick |
| 5 | 0 | 0 | Pause |
| 6 | 0 | 1 | Tick |

The two visits to phase zero have different futures. The active cycle
uses P+1 states. The full product implementation reserves two bit values
at each phase. Only the repeated phase needs both on this particular orbit.

## A clock and a stationary state with matching archives

Start two copies at (z,1) and (z,0). The first lies on the active cycle.
The second is fixed. Even their next phases differ. Use the command words
from SilentCounter with r of finite multiplicative order and z = (r−1)^d
nonzero. An observer archives the cumulative counts of all ordered
subsequences of A and B through depth d at every complete command boundary.
The two archives agree at every boundary, including counts crossing earlier
boundaries. They continue growing in both systems.

The observer does not record the phase, the bit, the controller's zero
test or elementary operation positions. Direct observation of the phase
after the first command suffices to separate these preparations. This is
a theorem about restricted observation. The controller computes from its
phase even when that phase is absent from the public record.

## What is still assumed

There is an ordered reversible update and a distinguished reference phase.
The update occurs at command boundaries. No autonomous implementation of
the elementary operations within a command, origin of the update order,
selection of the initial bit, or physical duration follows. The phase-only
obstruction concerns deterministic state, not a stochastic clock.

[AutonomousTick.lean](AutonomousTick.lean) proves the dwell bound, constructs
the permutation, checks the first return and fixed state, and connects
the command archive and displayed trajectory to SilentCounter. Run
atlas/check-autonomous-tick.sh and python3 -B atlas/test_autonomous_tick.py.
Gemini drafted the exhaustive phase-rule and permutation tests. A third
test checks the actual words and archives across two full cycles.
