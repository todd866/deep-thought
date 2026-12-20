# Same infinite record, different return times

An eight-site system changes one binary site per step. An observer sees
the same four-bit function of its state after every step, including step
zero. Two paths have identical readings forever. At step four one has
returned to its initial state and the other differs in four places.

| Step | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|---|
| Reading | A | B | C | D | A | B | C | D | A |
| First state | 0 | 1 | 5 | 4 | 0 | 1 | 5 | 4 | 0 |
| Second state | 86 | 84 | 80 | 81 | 89 | 91 | 95 | 94 | 86 |

States are decimal encodings of eight bits with site zero least significant.
Both rows repeat. A through D name four distinct readings. The observer
sees neither the numbers nor the sites being flipped. If the observer
knows the starting state, each next reading identifies the flipped site
uniquely. This is a precise distinction between detecting a change and
inferring the period of hidden motion.

## How the encoder works

Pair adjacent sites and number the pairs 0 through 3. Save the parity of
the whole word and the two-bit XOR of active sites' pair numbers. The last
bit is the parity of active odd-index sites, toggled when pairs 0, 1 and
2 each contain exactly one active site. This cubic term makes the effect
of a step depend on the state.

One or three flips change total parity. Two flips in different pairs change
the pair XOR. Two in the same pair preserve all pair parities but change the
odd-index bit. Thus the detector attains the [four-bit optimum](TRIPLE_SENSOR.md).
The sequence here consists solely of these four-bit readings. Giving an
observer every full selector tag at reset would reveal the input directly.

## Geometry and limits

Each vertex has one neighbour of each opposite-parity label. This gives
a graph covering of the complete bipartite graph K₈,₈. Following a visible
loop permutes the states above its starting label. For this loop the
permutation fixes eight of the 16 possible starts and moves the other
eight, as checked by [enumeration](test_slip_loop_sensor.py).
The [earlier loop model](META_LOOP.md) assigned permutations directly.
Here the permutation follows from the measurement rule and cube adjacency.

[Lean](LoopSensor.lean) verifies the detection guarantee, legal single-site
steps, identical infinite streams, impossibility of any return test on those
streams and uniqueness given an initial state. This is an existence example
under the stated observation rule. It does not imply that all optimal
encoders hide a period, or that any particular physical system does.

Run `sh atlas/check-loop-sensor.sh` and
`sh atlas/check-tests.sh -p 'test_slip_loop_sensor.py'`.
