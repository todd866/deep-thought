# A periodic display with a nonperiodic bit

Start with two empty natural-number counters and the direction set to growing. Each lap move one unit from the second counter to the first. When the second is empty, transfer the first counter back, adding one. The reverse branch removes one at a transfer and turns from shrinking to growing at the empty pair. These rules form a permutation on the two branches together.

Use offset zero whenever the first counter is empty, and offset one otherwise. The [six-tick writer](LAP_PROGRAM.md) toggles its register bit on offset zero and holds it on offset one. Starting at lap zero, the toggle laps are 0, 1, 3, 6, 10, 15 and so on. The visible label cycles through L choices while the hidden bit has no eventual period.

For any proposed period d and any waiting time, a sufficiently long sweep has an empty first counter at its start and a nonempty one d steps later. If the bit repeated with period d, its changes would also repeat, contradicting those two different commands.

The driver needs no prewritten tape. It does require unbounded counters. The joint permutation advances one lap at a time, using the six-tick writer's composite update. It presupposes discrete steps and a specific coupling rule. It does not derive a physical time coordinate.

## Finite replay

The initial offset pair 00 occurs only once. A reversible finite source of N states returns to its initial state within N steps, so at most N+1 commands can agree with this sequence. For a prefix of length n ≥ 2 the minimum is n−1 states if its final command is zero, and n otherwise. In the first case cycle through the first n−1 commands. In the second a return at n−1 would repeat zero too early. A cycle of length n always suffices.

[Lean](SweepClock.lean) verifies reversibility, the lap display, bit nonperiodicity and the N+1 replay bound. The exact prefix refinement is a paper argument. [Tests](test_sweep_clock.py) check both directions, simulate 10,000 laps for three displays and verify the refinement through length 256. Run [the checker](check-sweep-clock.sh) and `python3 -B -m unittest atlas.test_sweep_clock`.

[A bounded phase](PHASE_CARRY.md) gives a nonperiodic bit with exact real precision and a quantitative sampling bound.

[What can a learner read?](SWEEP_READER.md) separates exact age decoding from finite-state statistical learning.
