# Many independent planes force one shared clock

A walker traces a unit square in one plane. In a different plane the
walker traces a square in the opposite direction. At home the two areas
cancel. Must the recorder also return to its original internal state?

**Yes, if it solves the task with the least possible memory.** At that
limit a positive unit square in *any* plane performs exactly the same
operation on the entire register. The recorder can forget which plane
contributed a completed square. It must remember enough about each
unfinished trip to account for whatever comes next.

## The task

Use d ≥ 1 independent pairs of integer coordinates. The recorder receives
successive moves. It has no coordinate, clock or home input. Only when
the walker returns to the exact starting position do we inspect its
one-bit display. The display must say whether the sum of the signed
areas in all planes is divisible by a fixed positive integer m.

A horizontal block adds an integer vector to x. A vertical block adds
a vector v to y and contributes x · v to area. The device sees the
move, including its vector, and uses a fixed deterministic update.
There is no assumption that any update is invertible. Paths may cross
themselves and may pass home repeatedly without a reset.

The [formal model](AreaPlanes.lean) permits arbitrary horizontal and
vertical blocks. A device for unit moves can implement any such block
by spelling it out in a fixed coordinate order. A horizontal block
adds zero area and x stays fixed throughout a vertical block. Thus
the same minimum applies with just the 4d signed coordinate moves.
This translation is a paper argument.

| Independent planes | States for m = 3 | Bits in a fixed binary register |
| ---: | ---: | ---: |
| 1 | 9 | 4 |
| 2 | 27 | 5 |
| 3 | 81 | 7 |
| 10 | 177,147 | 18 |

The exact minimum is **m^(d+1) states**, with the entire sum
answered by one lamp. The state count grows exponentially in d for
m > 1. The bit cost grows linearly. One optimal implementation stores
each horizontal residue and a single running area residue.

## What every optimal device has in common

* **Reversal.** Each move followed by its negative restores every state.
* **A shared clock.** Every state lies on a cycle of length m under
  the unit square. Any sequence of positively oriented unit squares
  counts the same way, regardless of plane. A negative square undoes
  a positive one, even across planes.
* **A test for interaction.** From any state, doing horizontal x then
  vertical y produces the same final state as doing them in the other
  order exactly when x · y vanishes modulo m. For example, (1,1) and
  (1,−1) commute even though both coordinate pairs contribute.
* **Open paths.** For two paths from the same register state with the
  same exact displacement, the final states agree exactly when the
  areas agree modulo m. No reading away from home was required.

The clock counts oriented circuits. Time ordering
enters through the input word. The theorem explains how the demand to
answer a geometric question can force a common periodic update across
otherwise independent inputs. It does not derive a physical time axis
or select the dimension of space.

## Why one bit requires so much memory

1. Move from the preparation to a register state b with as few successors
   as possible under closed walks of zero area modulo m. Every such
   successor can return to b by another neutral walk. This handles
   devices that erase information during preparation.
2. If two paths from b lead to the same register state, complete the
   second path to a neutral walk, then return to b. The same suffix
   works from the first path. It yields a register return with the
   difference of the displacements. If the displacements agree exactly,
   the lamp forces the two areas to agree modulo m.
3. Reduce all displacements of register returns at b modulo m. They
   form a subgroup H. For two such paths with displacements (x,y)
   and (u,v), both orders restore b and have equal displacement.
   Their area difference is x · v − u · y. Hence this alternating
   form vanishes on every pair in H.
4. In the full residue space the form separates every nonzero vector
   from zero. Summing its complex characters over H and the full space
   in the two possible orders gives |H| |H⊥| = m^(2d). Since H lies
   inside H⊥, at least m^d cosets are necessary. No division in the
   residue ring is needed. Composite m works too.
5. Choose one exact integer displacement per coset. Reach it with
   each of the m possible areas by first inserting a rectangle in
   one plane. Step 2 separates every pair of these histories. At
   equality they exhaust the states. A closed walk holds the coset
   fixed and advances the phase by its area, which proves the clock
   and reversal laws.

The [spare-memory result](AREA_RESET.md) gives a sharp threshold
for recovering the same clock when the recorder exceeds the minimum.

## What remains free

The register need not store the horizontal residues. At m = 4 a
second design keeps the parity of each horizontal and vertical position
and a common phase equal to

    area − sum_i 2 floor(x_i / 2) y_i    modulo 4.

A vertical unit step changes this phase by the horizontal parity
times the signed step. Crossing a horizontal pair boundary changes it
by twice the vertical parity modulo four. At home the correction
vanishes. Both instruments use 64 states in two planes. Two east steps
from zero restore the parity instrument and change the horizontal
instrument. Their answers agree on *every* closed path. The alternate
design is a paper construction with executable checks.

Independence also matters. Force all d planes to trace identical paths
and the area becomes d times one area. The task then reduces to the
[one-plane problem](LOOP_AREA.md) with modulus m / gcd(m,d).
Four identical copies at modulus four have a constant lamp and need
one state. Four independent planes need 1,024.

## Verification

[Lean](AreaPlanes.lean) proves the lower bound and attainment
(`minimum`, `achieves`, `size`), the structure at equality
(`phase`, `forced_reversal`, `compare`), and the common response
(`shared_clock`, `period`, `commute_iff`).
The [tests](test_area_planes.py) compare both [recorders](area_planes.py)
with projected shoelace sums on all 5,120 closed six-step paths in two
planes and on seeded longer walks. They also check all 64 starting
states of each four-phase implementation and include dependent copies.

~~~sh
sh atlas/check-area-planes.sh
sh atlas/check-tests.sh -p 'test_area_planes.py'
~~~
