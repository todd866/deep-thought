# How much memory buys an earlier clock reading?

A sensor sends one bit per step. It fires on the last step of each
D-step block. A deterministic finite machine updates from its state and
this bit. A reader joins at an unknown step after any fixed warm-up and
must identify the joining step modulo m from w consecutive outputs.
There is no external timestamp or reset. The final decoder is free.

With positive m, D and w, write g = gcd(m,D) and Q = m/g. The minimum
number of machine states is exactly

    Q × min(g, max(1, D − w)).

The lower bound allows arbitrary output alphabets and irreversible
updates. Reversible updates attain it with the current state and sensor
bit visible together. The reader counts the first sample towards w.

| Samples allowed | States for a 24-step clock with one pulse every 12 steps |
| ---: | ---: |
| 1 | 22 |
| 6 | 12 |
| 10 | 4 |
| 11 or more | 2 |

## Why silence has a price

At a fixed offset inside a block there are Q different target phases
as the block number varies. At the first min(g,D−w) offsets (use zero
if w exceeds D), all w inputs are silent. Those offsets have distinct
residues modulo g, so all their target phases are distinct. Matching
internal states would force identical outputs throughout the window.
This costs Q states per offset. The [general grid bound](PHASE_SUPPLY.md)
still requires Q states when there are no silent windows.

## A reversible implementation

Count completed blocks modulo Q and track position within a block
modulo H = max(1,D−w). On silence add one to the position. On a pulse
add 1−D and advance the block counter. Each update is a translation
and therefore invertible. If a pulse arrives in the window, its position
fixes the starting offset. Otherwise that offset was below H and its
initial residue already identifies it. Together the two counters and
recorded pulses resolve time modulo lcm(m,D), hence modulo m. When
H exceeds g, simply count modulo m.

## If the display must also be binary

Keep just the Q-state block counter. Emit a bit on every pulse, set
to one only on wrap, and emit zero between pulses. This displays a
single pulse every L = lcm(m,D) steps. L−1 consecutive samples suffice
because the one missing pulse position identifies the all-zero window.
For m > 1, starts at zero and one coincide for L−2 samples, so this
particular display needs the full wait. Other binary displays may be
faster. For m = 1 no observation is needed.

This closes the input alphabet question for the best selectable grid
in the earlier result. The model presupposes discrete steps and an
initial alignment. It measures memory states, without charging for
sensing, the display, the decoder or energy.

[Lean](PulseRead.lean) · [Axiom check](check-pulse-read.sh) · [Finite tests](test_pulse_read.py)
