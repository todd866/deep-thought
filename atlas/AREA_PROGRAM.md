# One clock trace, every permutation of a finite register

Watch the phase of a clock at every step. You also see the compass
direction and the horizontal position within the plane currently in
use. The plane's identity is hidden. Can you tell whether a machine
is sitting idle or performing a reversible computation?

In this construction, **every permutation of the private register can
produce exactly the same observed sequence**. The same program works
for every input value. The machine uses the minimum number of states
required just to protect those values while answering its area question.

Take a register of three bits. In one run nothing changes. In another
a Toffoli gate flips the last bit exactly when both earlier bits are
one. It exchanges 110 with 111 and leaves the other six inputs alone.
Watching the clock more often cannot distinguish these runs. Observing
which plane carries each move, or reading the prepared register after
the operation, changes what can be inferred.

## What the machine must do

A walker moves in d independent pairs of integer coordinates. At home
a lamp must say whether the sum of the signed areas is divisible by
m ≥ 2. A correct finite device for this task needs at least
N = m^(d+1) states. From a stable preparation, retaining k internally
distinct neutral histories through every common future input requires
[at least kN states](AREA_RESET.md).

The machine uses exactly kN states. It keeps d horizontal residues, one
shared area phase and a private value j modulo k. A horizontal move
updates one horizontal residue. A vertical step adds or subtracts that
plane's horizontal residue from the phase. The lamp sees only whether
the phase is zero.

One plane also operates on j. On a north step, inspect its horizontal
residue x and the **arrival** phase z.

| x | z | Update |
| ---: | ---: | --- |
| 1 | 0 | Add one to j modulo k |
| 0 | 1 | Exchange register values 0 and 1 |

Every other pair leaves j unchanged.

South uses the inverse operation at the departure phase. The residue
pair uniquely identifies the same edge in reverse. Every compass move
is reversible on the entire state space. The clock phase participates
directly in selecting an operation.

## Two closed walks are enough

Start with horizontal residues and phase zero. In the active plane
use the following words, reading left to right.

* **A** goes east, north m times, west, then south m times. The last
  north step wraps the phase to zero and advances j once. The area is m.
* **B** follows `E N W N E S W S`. The first north step sets the phase
  to one. The next north step at horizontal zero exchanges 0 and 1.
  The remaining steps restore the phase and position. The area is zero.

Both restore the prepared clock setting. A and B suffice even with
just one plane. Rotate the desired adjacent pair to 0 and 1, exchange
them and rotate back. Adjacent exchanges generate all permutations.
In particular all k values can be written by neutral walks and every
possible continuation preserves their internal distinctness.

The starting phase and position matter. An east step before A and a
west step afterwards give the same total signed area but decrement j.
Another plane can also raise the common phase to one, enable a swap
in the active plane and then undo its own area contribution. The
[tests](test_area_program.py) check both interventions.

## Hiding the program from a specified observer

With a second plane, repeat the same pair of walks A then B in every
frame. Independently choose which plane carries each walk.

| Instruction | Plane for A | Plane for B |
| --- | --- | --- |
| Hold | Other | Other |
| Advance | Active | Other |
| Exchange | Other | Active |

The other plane updates the same clock while bypassing the private
gates. Each slot starts with zero horizontal position and phase.
The direction sequence is fixed. The selected horizontal position and
the global phase agree step for step across all three instructions.
The same argument gives identical times of return home since the two
paths always start at home and stay within their selected plane.

Pad shorter programs with holds to use one common frame count.
There are finitely many permutations, so a common length exists.
[Lean](AreaProgram.lean) proves the equal sample lists for arbitrary
finite registers. The separate executable search finds the following
shortest common lengths in this three-instruction alphabet for m = 3.
A frame then contains 16 unit moves.

| Register values | Permutations | Frames | Moves |
| ---: | ---: | ---: | ---: |
| 2 | 2 | 1 | 16 |
| 4 | 24 | 6 | 96 |
| 6 | 720 | 18 | 288 |
| 8 | 40,320 | 35 | 560 |

The state bound counts the recorder. It excludes the external source
choosing the path, the effort of compiling the program, and the
physical cost of movement or readout. This is finite reversible
computation with an ordered input. It leaves the origin of that
ordering open. The observations alone cannot establish that a
particular underlying system runs any such program.

The [autonomous construction](ORBIT_MACHINE.md) internalises the
route selection and counts the states needed to resume the same
program after a change to its input.

## Verification

The [Lean checker](check-area-program.sh) loads the area and retention
proofs first. The key statements are `correct`, `reversal`, `count`,
`prepared`, `retained`, `programmable`, `trace_equal` and `uniform`.
The proof of `uniform` uses a generous common length. The numerical
optima above come from breadth-first search in [Python](area_program.py).

For k = 1 through 8 the tests replay each instruction from each input
and compare with independent integer displacement and signed area
accumulation. They then compose those measured transition tables for
all permutations. The Toffoli comparison additionally runs every unit
move from all eight inputs at four moduli.

~~~sh
sh atlas/check-area-program.sh
python3 -B -m atlas.area_program
sh atlas/check-tests.sh -p test_area_program.py
~~~
