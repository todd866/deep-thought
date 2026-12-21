# Delaying the pulse can make the answer arrive sooner

The [unknown-wire problem](SLIP_WIRE.md) has an exact solution while
both rotors and taps remain active. With N positive and the same four
initial phase choices per rotor, allow every initial configuration of
the 2N+1 wire bits. Read the boundary at tick zero and after every
update. Leave the pulse off for 2N updates, then pulse on the next
update. At tick 4N all initial rotor phases and all initial wire bits
are uniquely recoverable.

## How a moving system supplies its own reference

Before the pulse, scheduled rotors advance by half a turn. The two
prepared heights 2 and 5 exchange, while the alternating questions
continue to return zero. The detector sees the original wire contents
in order during the first 2N+1 readings. No wire is cleared. The last
reading of this interval is also the state immediately before pulsing.

The delay is even, so the same alternating rule is in phase for the
next 2N updates. The known wire pattern at the pulse can be subtracted
from these readings, recovering the rotor configuration at the pulse.
Inverting the unpulsed updates then gives the initial configuration.

[SlipWarm.exact](SlipWarm.lean) proves a bijection between complete
initial states and records. The proof groups the second interval's
bits into pairs, matching the [alternating detector](SLIP_DUPLEX.md).
The capture map composes the two intervals at their shared state.

## Why 4N+1 readings are optimal

The lower bound no_shorter applies to consecutive binary readings from
tick zero when the first wire circuit adds an arbitrary rotor-dependent
word to the unknown wire. This includes prescribed pulse timings with
wire-independent rotor dynamics. For every rotor preparation one can
choose a wire giving exactly the same initial circuit. The remaining
readings must distinguish all 4^N preparations, requiring 2N more bits
even if only the rotors need recovery. The argument allows arbitrary
subsequent readout. It does not cover controlled initial wires, skipped
samples, or apparatus with feedback from wire bits into the rotors.

## Numerical comparison

Exhaustive first identification times in readings, including tick zero.

| N | Pulse immediately | Pulse after 2N updates |
|---:|---:|---:|
| 1 | 5 | 5 |
| 2 | 9 | 9 |
| 3 | 14 | 13 |
| 4 | 23 | 17 |
| 5 | 27 | 21 |
| 6 | 33 | 25 |

The immediate column is numerical. An unknown starting bit adds the
same offset each time it circulates. XOR of consecutive visits removes
it. Equal differences through a deadline also suffice for a collision
because the first circuit can always be matched. For three rotors, the
initial states (5,2,5) with wire 0110100 and (2,12,9) with wire 0000000
give identical first 13 readings and different fourteenth readings
under immediate pulsing. The delayed guarantee holds for all N. It
does not assert that delaying is always strictly faster or that 2N
is the earliest possible optimal pulse time.

Run atlas/check-slip-warm.sh and python3 -B -m unittest atlas/test_slip_warm.py.
The tests also enumerate every joint starting state through N=3.
This model assumes ideal readout and a supplied clock.
