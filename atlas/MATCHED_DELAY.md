# A reversible message can recognise both sampling marks

A three-cell relay reaches its [midpoint](MIDPOINT_CLOCK.md) at tick 13. A one-hop-per-tick message announcing it arrives at tick 15. For a hidden half-turn every three ticks, sampling at launch and tick 15 erases the hidden coordinate. Taking both readings on message arrival gives ticks 2 and 15. The determinant magnitude returns to √3/2.

## Matching the delays

Launch a fresh message every tick. It reads site i (numbered from zero) i ticks after launch. The [moving readout](DIAGONAL_READ.md) is invertible. An all-ones launch produces a staggered word of ones. An all-zero launch produces 020202… because the downstream rule takes a uniform zero background to twos and back before boundary changes can arrive.

At each site assign digit 0 for the expected alternating symbol, 2 for a one, and 1 otherwise. Add that digit to a dial modulo 2k+1, starting at zero for k cells. Each addition is reversible given the digit. At the last site, zero identifies the all-zero snapshot and 2k identifies all ones. All other outcomes reject both marks.

For period m = 3^k the two messages arrive at k−1 and k−1 + ⌊m/2⌋. Equal delays preserve the optimum for every nontrivial divisor of m as the calibrated half-turn length. The physical sampling phase shifts. Exact reconstruction needs that phase, fixed rotating-frame amplitudes and a retained reading. The construction requires no separate elapsed-time counter. It still assumes synchronous transport and a prepared message.

## Why 2k+1 message states are necessary

Require an exact answer on every start. Every digit word occurs because the staggered read is bijective and each site's recoding is a permutation. A reversible message evolves injectively for each input at each fixed position. It has no side channel, scratch space, or access to earlier inputs.

At depth zero one state is reachable. Appending the neutral digit 1 preserves the number of distinct states by injectivity. Each resulting word has already missed both targets. The two perfect prefixes must occupy two additional states. Each can still reach its own target by appending matching digits, whereas none of the neutral extensions can. This adds at least two states per site. The dial meets the bound.

For 100 sites a reversible reader needs 101 states to recognise one mark and 201 to recognise both. The latter fits in eight bits per message. A stream with overlapping messages also needs storage for messages in flight. The bound excludes routing, initialization, readout and reset costs. It makes no thermodynamic claim.

## Checks

- [TwoMarks.lean](TwoMarks.lean) proves the sharp one-pass bound and modular construction. Run `atlas/check-two-marks.sh`.
- [MatchedDelay.lean](MatchedDelay.lean) checks the local labels, snapshot recognition, both scheduled marks and recovery at their arrival phases. Run `atlas/check-matched-delay.sh`. The overlapping transport implementation is tested in Python.
- [Simulator](test_two_marks.py) checks all 9,840 starts for lengths one through eight and two cycles of overlapping messages at each length. Gemini drafted the simulator. Additional tests check modular reversibility and the unequal-delay failure. Run `python3 -B atlas/test_two_marks.py`.

[Reusing the detector](CLOCK_ECHO.md) gives a reversible return path and accounts for the extra clocks it uses.
