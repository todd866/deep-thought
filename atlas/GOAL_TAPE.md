# What does an infinite reversible history say about choice?

Take any binary record, however complicated. The same reversible law
can produce it with every recorded decision responsive to a goal,
with none responsive, or with any specified subset responsive. Even
the whole passive record leaves those cases indistinguishable for the
preparations below. A single controlled replay distinguishes them all.

## One law

A world has an integer head position, three read-only two-sided tapes
(fallback f, goal g, gate m), and a writable two-sided memory. At position
i select g(i) if the gate is open and f(i) otherwise. XOR the selected
bit into memory cell i and advance one step. Back up one step and repeat
the XOR to undo it. This is a bijection on all worlds, including those
whose memory was already occupied.

Start at zero with blank memory and set f = g to the desired record.
For every gate tape the visible memory after n steps is precisely that
record on [0,n) and blank elsewhere. The observed goal and action also
agree at every step. The construction supplies the tapes. It does not
generate complexity from a simpler initial condition.

## A precise sense of control

Keep the fallback, gate and blank preparation fixed. A set of positions
is controllable by time n if every assignment on it can be realised by
varying the goal tape alone. [Lean](GoalTape.lean) proves this holds
exactly for subsets of the open gates in [0,n). Thus one and the same
passive transcript permits all 2^n patterns of sensitivity, including
zero and n independently controllable bits.

Reset to the same preparation and complement each goal bit. XOR the
two records. The result on [0,n) is exactly the hidden gate tape.
This intervention varies a specified input. With the complete initial
state fixed, the dynamics still have exactly one successor.

## Relation to the clock and agency questions

For instance, use a pulse followed by one ordinary tick, then a pulse
followed by two, then three, and so on. Two successive pulses identify
the intervening gap and hence the starting age. The [timestamp condition](FAULT_RETURN.md)
can hold with all gates shut. Even an age-revealing history alone gives
no lower bound on responsiveness. The [sweep analysis](SWEEP_READER.md)
shows that this pulse schedule cannot teach the finite statistical reader.

The [open agency model](OPEN_AGENCY.md) leaves selection among allowed
actions open. This example instead fixes the dynamics and varies the
initial goal. The experiment identifies a causal dependence under those
interventions. A switch can pass it. It says nothing by itself about
who formed the goal, whether alternatives exist at one complete state,
or whether a physical agent possesses free will. Reversibility permits
even a two-state toggle, so unbounded complexity is an additional premise.

[Audit](check-goal-tape.sh) checks the inverse laws, record formula,
passive equivalence, exact control criterion and complementary probe.

[Acquiring a goal](GOAL_HOLD.md) derives an exact state cost and hidden age decoder when a relationship is retained after an episode.
