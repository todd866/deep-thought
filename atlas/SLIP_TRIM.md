# A local reversible gate makes the earliest crossing certain

In the [transit experiment](SLIP_TRANSIT.md) a source distinction crosses
D sites at the earliest possible update with [probability](SLIP_ODDS.md)
(4/7)^(D−1) under independent uniform phases. One blank bit per intermediate
rotor suffices to guarantee that deadline for **every** downstream phase
assignment. The two source alternatives leave identical flags.

## What the gate actually sees

Immediately before its first possible signal-bearing kick, a relay has
phase p. The incoming control could select either of two kicks. Check
whether p+7 and p+1 have equal neutrality (forward), or p−7 and p−1
(inverse). If so, shift p by two positions. Site zero and the endpoint
do not need gates. This test uses only p and the chosen direction.

The reversible gate XORs that test into a bit, then shifts by two if
the resulting bit is set. Subtract the conditional shift and repeat
the XOR to undo it. With a blank bit, the two possible kicks now always
give different neutrality readings. A permutation of a single phase
alone cannot avoid all failing inputs.

[SlipTrim](SlipTrim.lean) proves the gate permutation, separation for
every phase, and induction through arbitrary timing layouts. The two
copies agree at each gate just before its cue, hence they write the
same bit (same_record). The next neighbour can still distinguish their
signals. The unmodified endpoint first differs exactly at D+F or D−F
(raw_end), where F counts phase mismatches. The flags store corrections,
not which source was applied. This does not imply independence from all
possible source histories.

## Resources and limits

At D = 301 this uses 300 one-bit registers. The previous [243-bit
threshold](SLIP_RESERVE.md) concerns an unrestricted global preparation
before propagation. The gates here act during propagation. The two
resource models differ, so their difference is not a proved locality
penalty. The cue for each gate is supplied by the known schedule.
No hardware latency or cost of obtaining the cues has been included.
This establishes controlled transmission, not spontaneous synchronisation.

The Lean recurrence reads the old left input forward and the restored
left input in the inverse experiment. In the full timer simulation
the forward shift is added after the simultaneous kick, using the flag
computed before it. In the inverse experiment it precedes the inverse
step. Each controlled experiment has its own undo sequence. Running it
backwards uncomputes the flags while also undoing the crossing.

Run atlas/check-slip-trim.sh and python3 -B -m unittest atlas/test_slip_trim.py.
The test covers every five-rotor tail in both directions and clock
layouts, plus selected 302-rotor examples. The relation between the
recurrence and full timer permutation is tested numerically.
