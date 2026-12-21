# How much hidden motion does an output require?

For the [reversible controller](AUTO_MIRROR.md), each block applies K
then J. Both are involutions. K preserves the command. Count a change
when K moves the controller state, even though the command stays fixed.
The [port construction](MICRO_CONTROLLER.md) identifies this event with
a change of the controller at the midpoint crossing.

## A finite test with an exact answer

Take a word of length m ≥ 1. Observe its repeated output for m + 2r
samples, where r = floor((m−1)/2). Examine the middle m positions.
At each position compare commands at equal offsets to the left and
right, out to distance r. Count the centres with at least one mismatch.

**That count is the minimum number of midpoint changes over those m
blocks.** Every implementation must move at each counted position.
One implementation attains all these bounds simultaneously. A competing
controller can have infinitely many states, and need never return to its
initial state. It only has to match the observed sample.

| Repeating word | Minimum | Maximum |
|---|---:|---:|
| AAAA | 0 | 4 |
| ABAB | 0 | 4 |
| AAB | 2 | 3 |
| ABC | 3 | 3 |
| ABBA | 4 | 4 |
| AABCBA | 4 | 6 |

ABBA reads the same backwards, yet its reflection axes fall between
commands. Neither axis fixes a command position. By contrast, the
axis through individual positions in AABCBA fixes its two centres at
indices 0 and 3.

## Argument

Writing T = JK, the identity T^j K T^j = K holds for every j.
If K fixes the current state, the state j blocks ahead equals K
applied to the state j blocks behind. Their commands coincide. This
necessity holds for any observed record.

For attainment, store the cyclic command window. K reflects it about
the current command and J reverses it, so T rotates by one place.
The test compares each reflected pair. For even m the opposite
position reflects to itself. Thus K moves exactly when the test finds
a mismatch. This is also the state-minimising construction for the
returning cyclic problem in AutoMirror. Its state lower bound requires
a return assumption that the motion lower bound avoids.

For the maximum, append a bit flipped by both K and J. It resets after
every block. Even the entire infinite command sequence is unchanged.
This bit is deliberately redundant. The result measures changes of
state in this architecture, with no inference about useful work, heat,
or which physical implementation generated a trace.

[Lean](HiddenMotion.lean) uses n = m−1. Run
`atlas/check-hidden-motion.sh` and
`python3 -B -m unittest atlas.test_hidden_motion`.
The [tests](test_hidden_motion.py) enumerate all ternary words through
length eight and all pairs of involutions with compatible binary
readouts on up to four labelled states from a designated start.
