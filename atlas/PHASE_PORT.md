# Which receiver signal saves memory?

Keep the [same eight-state receiver and nine corrections](SENDER_MEMORY.md)
for 512 transitions. The sender may read one specified function of the
current receiver state before choosing its next state and the pulse.
It has no time index or other input. The table counts sender states,
excluding the receiver, with free readout and unrestricted transition logic.

| Accessible feedback | Deterministic minimum | Reversible minimum |
|---|---:|---:|
| None | 258 | 511 |
| First register x | 172 | 341 |
| Alternating clock c | 130 | 256 |
| Four-step phase h | 66 | 128 |
| Full receiver (x,h) | 44 | 86 |

Here c is the parity of the three readings. It changes every step
regardless of the pulse. The first register x changes exactly on pulses.
Both are one-bit signals. Seeing the regular phase saves more memory
for exact timing in this family. This is a comparison of two specified
observables, with no optimisation over other binary readouts.

## Phase only

For a horizon of 2P transitions let P be a power of two and r the
number of phase values, also a power of two, with 2 ≤ r ≤ P/4.
Observe the joint state of sender and phase at times 0,r,2r,… .
The phase always returns to zero and the hidden state undergoes
a fixed r-step update. Since rt is a positive power of two exactly
when t is, these samples must generate the same pulse pattern at
the shorter horizon 2P/r. The independent sender bound gives
P/r+2 states. Attain it by counting completed phase cycles through
P/r, then entering one silent sink. Use the count and current phase
to emit the prescribed pulses before the sink.

In a reversible system M sender states and r phase values give rM
states generating the whole pulse sequence. Hence rM ≥ 2P−1, or
M ≥ 2P/r by integrality. Count phase cycles modulo 2P/r to attain
the bound. This counter and phase advance bijectively. In particular
reading c gives r = 2 and reading h = 2y+c gives r = 4, where y is
the receiver's second register.

## First register only

Take P = 4^k with k ≥ 1. The pair (sender,x) generates the pulses by
comparing x before and after the update. Thus the first P+2 pairs
are distinct by the independent sender theorem. The first P+2 values
of x contain (2P+4)/3 zeros. To count them, include the initial two
zeros and the zero runs of lengths 2,8,…,P/2. The remaining entries
are ones. Number occurrences separately within each bit value, then
hold the last pair fixed for the rest of the horizon, when x stays one.
This attains (2P+4)/3 hidden states.

For reversible updates, x at time zero and P is zero. Throughout
P+1 through 2P it is one. A candidate period d ≤ P conflicts at P
and P+d, and a longer period conflicts at zero and d. Every observed
pair must therefore be distinct. The one runs have lengths 1,4,…,P
and require (4P−1)/3 hidden states. Number occurrences as before
and close the visited pairs into one cycle. Fix unused pairs.
The pulse is the XOR of the old and new x in either construction.

## Why reversibility applies to the observed pair

For fixed sender and accessible state, the remaining receiver coordinates
are updated by a permutation. When x is visible the remaining phase
advances modulo four. When c is visible the unread x and y undergo
XOR by the chosen pulse and c. When h is visible only x remains.
Consequently a collision in the observed part cannot be hidden by the
unread part, since both permutations cover its entire range.

[Lean](PhasePort.lean) proves the rescaling identity, phase sampling and
lower bounds, the permutation argument and the first-register multiplicity
bounds. The counts and attaining constructions are derived above. The
baseline and full receiver bounds are in [Sender memory](SENDER_MEMORY.md).

[Tests](test_phase_port.py) search for compatible repeated suffixes, verify
phase counters through P = 4096 and check the first-register constructions
through P = 16384. Run atlas/check-phase-port.sh and python3 -B atlas/test_phase_port.py.
