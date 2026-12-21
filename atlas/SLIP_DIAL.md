# Reading a reference only when the detector changes

Take the [change-only record](SLIP_EVENTS.md) with a known wire and a
known active window of 2N updates. Label the first update 0. A separate
reference advances once per update. Read its label only when the boundary
bit changes. The end marker supplies no reference reading. The observer
knows the initial boundary level, so the changed levels alternate.

Let k be the number of events and S = 2N − k the silent updates. For k > 0
a calibrated cycling reference identifies every initial rotor configuration
with that count **exactly when its period exceeds S**. For zero events
there is only one possible change pattern. A period selected in advance
to cover every count must reach 2N because a single event can occur anywhere.

## Why the threshold depends on silence

Index events from zero. Event i occurs at i + x(i), where x(i) counts
silent updates before it. These counts are nondecreasing from 0 through S
(with either endpoint possibly absent). Conversely each such sequence
places k strictly increasing events within the window. The remaining
silence follows the final event.

For any prescribed reference labels, each window [i,i+S] must contain
S+1 distinct labels. That condition suffices because the event index is
known. It is necessary because one can place all earlier events as early
as possible and all later events as late as possible. Any two positions
in the window then give valid alternatives with identical other readings.
[SlipDial.bridge](SlipDial.lean) uses the rotor bijection to turn a label
collision into two distinct physical preparations in this model.

A period S+1 attains the minimum alphabet. Subtract the event index from
each registered phase modulo S+1 to recover its silent prefix. At 100
rotors and 100 events, period 101 suffices and 100 fails. This measures
states of the reference, not bits in the whole record. The reference
runs during silence and its readings consume record space.

## Why a common origin matters

Shift a consecutive block of k events from positions 0 through k−1 to
positions 1 through k. For 0 < k < 2N both occur. Start the first
reference one update ahead of the second. Every event then sees exactly
the same reference argument, even if the label is an unbounded integer.
This ambiguity survives any collection of references sharing the offset.
A reference observation at the window boundary could distinguish the
offsets. The result assumes none.

The model presupposes common update order and a clean reference rate.
It isolates the role of a shared origin in reconstruction. It does not
derive an autonomous clock or choose a preferred physical time.

Run atlas/check-slip-dial.sh and python3 -B -m unittest atlas/test_slip_dial.py.
