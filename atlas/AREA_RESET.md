# How much memory can stay hidden from a shared clock?

A walker traces a closed path. A lamp tells us whether the signed area
is even. Two circuits of the same area can leave the lamp and the
walker in exactly the same condition while the recorder remembers
which circuit occurred. Can another walk remove that distinction
without disturbing the area record?

Here is one answer for a seven-state machine.

**East, north, east, north, west, south, west, south.**

This walk returns home with area two. It reduces the seven possible
register states to four, preserving the horizontal and area parities
of every starting state. Repeating it has no further effect. No shorter
closed walk of even area does this for that device. Give the machine
its eighth state and every move can be made invertible, preserving a
hidden bit through every future walk.

## The general result

Use the [same task as before](AREA_PLANES.md). In d independent
coordinate planes, a finite deterministic machine sees horizontal and
vertical moves. It reports at home whether the sum of signed areas is
zero modulo m. Assume d ≥ 1 and m ≥ 1. The minimum state count is
N = m^(d+1).

**Below 2N states there exists a single fixed walk P with the following
property.** Run P from the preparation, follow any input history, then
run P again. Compare two such experiments with the same exact integer
displacement. Their final internal states agree **if and only if** their
area residues agree.

P itself returns home with area zero modulo m. Its action is idempotent
on the entire register. It consists of ordinary moves selected in
advance for the particular machine. It needs no feedback, state readout
or reset control. Its existence gives no general estimate here of how
long it takes to find or execute.

After the initial P, any prefix may be followed by a positive unit
square in any plane and a final P. The final state is independent of
the plane. Repeating the square n times before that last P gives the
same state as zero repetitions exactly when m divides n. Thus the
same clock can be recovered across planes even when the unprocessed
internal states diverge.

For two planes and m = 3 the minimum is 27. The guarantee runs through
53 states. At 54 states a machine can keep a permanent distinction
between circuits in different planes, despite giving the correct answer
on every return home. This is a sharp worst-case threshold. A larger
machine can still discard distinctions.

## The cost of a private record

Call a preparation stable when any state reached from it by a neutral
walk can get back by another neutral walk. Here neutral means exact
zero displacement and zero area residue. Every correct finite machine
can reach such a preparation by a neutral walk.

Suppose k neutral histories from a stable preparation stay internally
distinct under **every common continuation**. The exact minimum is
**kN states**. For k = 2 one additional protected binary distinction
doubles the required state count.

The [programming result](AREA_PROGRAM.md) reaches this same bound
while also implementing every permutation of the k private values.

For attainment, take the ordinary N-state recorder and attach a counter
modulo k. Count positive horizontal unit steps on a chosen axis. For a
horizontal block count the positive part of its displacement there.
Going one step out and one step back writes one count without changing
the lamp or displacement. Every gate is injective, so common future
inputs preserve all k alternatives. At k = 2 a square in that plane
toggles the bit. A square in another plane leaves it alone.

Persistence here concerns distinguishable internal states. The lamp
need never reveal the private value. This separates storage from
readout and from a claim about the energetic cost of erasure.

## Why the same walk works for every history

1. Among neutral words choose one with smallest image on the whole
   finite state space. No continuation can merge two states of that
   image. Otherwise append a geometric completion to make the whole
   sequence neutral and obtain a smaller image.
2. The chosen word permutes its own image. A positive power P fixes
   every state in it. Each such state is stable. Indeed, any neutral
   trip followed by P also permutes the image, so enough repetitions
   take the state back.
3. From a stable preparation there are at least N mutually disjoint
   sets of states reached at specified displacements and area residues.
   This is the [area packing argument](AREA_PLANES.md). If k states
   in the image occur at one common displacement and phase, append
   the same trip to each to reach any desired label. Step 1 keeps
   them distinct. This costs at least kN states.
4. Below 2N, at most one image state remains per exact displacement
   and area residue from the prepared start. P sends every history
   into that image without changing its label. Different residues at
   equal displacement cannot meet, since a common completion would
   force contradictory lamp readings.

## Why the preparation matters

With just N + 1 states, start at a special state used once. Let the
first horizontal move select horizontal offset zero and the first
vertical move select a fixed nonzero offset v. Then use the ordinary
meter. Its area bias is v dotted with the net vertical displacement,
which vanishes at home. The lamp is always correct.

East–west and north–south are both neutral. They leave different
offsets that no common future word can merge. A fixed preparation
before the histories eliminates the initial choice. This explains
why the kN bound specifies a stable preparation and why the two-sided
experiment uses P twice.

## Checks

The [Lean proof](AreaReset.lean) represents a word as a path acting
on functions, so the same input acts on all states. See `retract`,
`multiplicity`, `synchronize`, `common_tick`, `readback`, `retained_cost`,
`counted_retains`, `obstruction`, `different_ticks` and `fork_survives`.

The [search](area_reset.py) uses one plane at m = 2. The seven-state
recorder clears the extra bit whenever the two base residues are
both zero. The eight-state version omits that clearing step. The
[tests](test_area_reset.py) check the reachable states, the transition
tables and all 441 shorter closed walks independently of search pruning.
The eight-step optimum concerns only this example with unit moves.

~~~sh
sh atlas/check-area-reset.sh
python3 -B -m atlas.area_reset
sh atlas/check-tests.sh -p test_area_reset.py
~~~
