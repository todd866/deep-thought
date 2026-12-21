# When a pulse has to change memory

A pulse arrives on the final step of each D-step block. A machine
has one bit of memory and one bit of output. Its two fixed rules give
the next memory and current output from the current pulse and memory.
After any fixed warm-up, a reader joins at an unknown step. How many
output samples guarantee the joining phase modulo 2D?

**The memory update can ignore the pulse exactly when D is odd.**
For every even D, an independent bit fails at every finite deadline,
even if the output rule sees both signals. For every odd D, independent
memory reaches the fastest possible deadline. Both systems share a
discrete step and a prepared alignment. Independence here refers only
to the memory update.

| Pulse spacing D | Target cycle | Fewest samples | Optimal memory rule |
| ---: | ---: | ---: | --- |
| 3 | 6 | 3 | Flip every step |
| 5 | 10 | 4 | Flip every step |
| 12 | 24 | 12 | Flip on the pulse |
| 13 | 26 | 12 | Flip every step |

The exact minimum is D−1 for odd D at least five and D otherwise.
All attaining updates are reversible. At D = 12 this improves the
[earlier binary display](PULSE_READ.md) from 23 samples to 12.
Seeing the state and pulse separately would take 11.

## How to read it

Flip on pulses and display the current memory. D samples suffice.
Adjacent differences reveal D−1 pulse positions. If none fires, the
omitted position is determined. The first bit gives block parity.

For odd D at least three, flip the memory every step and invert its
display on the pulse. Any two candidate windows of at least three
samples share a position at which neither input pulses. Agreement
there forces the same alternating phase throughout. The displayed
bits then determine pulse positions, hence the starting offset with
D−1 samples. Parity and offset determine the phase modulo 2D because
2 and D are coprime. D = 1 needs just the alternating bit.

## Why even periods need coupling and an extra sample

Starts D apart receive identical future inputs. Their memory states
must differ or no future output can distinguish them. This forces
each used transition to permute the two states. An autonomous update
therefore returns after every even number of steps, a contradiction.

The [silent-window bound](PULSE_READ.md) already requires D−1 samples
for D at least two. For even D suppose D−1 suffice. The two blocks
begin with opposite states and their first D−1 inputs are silent.
The silent output must distinguish the two states. At the first pulse
the machine must change the output from what silence would give, or
the window ending there would duplicate a silent window. There is
only one other output bit. Starting at the pulse now duplicates a
silent window beginning in the opposite state to the pulse state.
Indeed D−2 silent updates cancel in pairs, so after the first sample
the two memory states coincide and all remaining inputs are silent.
This contradicts exact decoding. For D = 1 and 3 ordinary word
counting gives the necessary one and three samples.

[Lean proof](PulseParity.lean) · [Axiom check](check-pulse-parity.sh) · [Exhaustive checks](test_pulse_parity.py)
