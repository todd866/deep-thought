# How much registration makes a clock readable?

Use the [oscillator array](ORBIT_AGE.md) with periods 3, 5, 7, … and
alternating drift rates 1 and 2. The phase at coordinate i is the residue
of rate(i)t + k, where k counts the enhanced moves among t updates.
The observer sees the current phases and a discrete memory label.

**Every fixed finite stock of labels fails to support a continuous,
strictly increasing clock. Yet any nondecreasing, unbounded sequence of
integer labels suffices for exact age, however slowly it grows.**

Continuity here uses the product topology on the phases. For a discrete
age output this means that around each reachable state finitely many
phase readings suffice. The reader may change which coordinates it
inspects with the label. There is no uniform limit on accessible periods.

## Why finite memory fails

Follow just the drive with no enhanced moves. Suppose the label at
each age is chosen arbitrarily, even with hindsight. Every open
neighbourhood of a visited state is visited again at a later age.

If the current labelled state could be isolated from all later occurrences
of that label, restrict to its isolating neighbourhood and move forward
to the next visit. One label has now been excluded from the remaining
visits. Repeat within successively smaller open neighbourhoods. With
only finitely many labels this cannot continue.

Thus arbitrarily late in the run some state is approached by later states
bearing the same label. A strictly rising real clock has already risen by
a positive amount after the first step and cannot be continuous there.
Theorems obstruction, finiteTrap and noClock prove this even if continuity
is required only on the states actually visited with each label.

## Why sparse registration suffices

For each label l choose a horizon H(l) by which the nondecreasing label
sequence has exceeded l. While the label is l, age lies below H(l).
Coordinates 2H(l) and 2H(l)+1 then give t+k and 2t+k without wrapping.
Subtract them to obtain t. The next label can be calculated from t+1
using that same snapshot and label. Theorems threshold, autonomous and
selfUpdate prove this without supplying the update rule an external
step index. The rule must still run at each move.

For example, the label floor(log₂(t+1)) changes at ages 1, 3, 7, 15,
31, … . An upper horizon for label l is 2^(l+1)−1. Much slower growth
is possible at the price of access to much larger periods. The general
existence result does not guarantee efficient computation of the horizon.

## A sharp price with fixed sensors

Now fix two particular coordinates, 2j and 6j+3. Their periods are p and
3p with p = 4j+3. Subtracting the two readings modulo p gives t modulo p,
independently of the shared drive. To recover age through an inclusive
horizon H the minimum number of distinguishable memory labels is

    floor(H / p) + 1.

The quotient floor(t/p) attains this. Along the all-enhanced trajectory,
ages 0, p, 2p, … all give the same two zero readings and require different
labels. See residue, exactPair, aliasPair, price and attain. In particular
periods 7 and 21 need exactly 100 labels through age 699 and 101 through
age 700. This counts possible memory states, not bits written or heat.

The two resource regimes differ. The first permits progressively larger
periods. The second fixes the sensors and charges the missing range to
memory. Neither result derives irreversibility, energy cost, or the
existence of discrete updates from the underlying physics.

Run atlas/check-orbit-memory.sh and python3 -B -m unittest atlas/test_orbit_memory.py.
