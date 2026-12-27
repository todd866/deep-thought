# A one-bit question forces a reversible clock

A walker moves east, west, north or south on a square grid. A finite
recorder sees each move in turn. Whenever the walker returns home we
ask one question.

**Is the signed area enclosed by the walk divisible by three?**

Nine internal states are necessary and sufficient. At nine states,
every correct recorder must undo an east step with a west step and
a north step with a south step. Each circuit of the unit square in
the same direction advances a hidden clock of period three. This
holds even though the only required output is a yes or a no.

The result allows the designer to use irreversible updates. Reversibility
follows from the task and the state budget. A tenth reachable state
allows a correct device to discard a distinction.

The [many-plane extension](AREA_PLANES.md) asks one question about
the total area. At minimum memory a unit square in one plane can
undo an oppositely oriented square in any other plane.

## An intervention that reveals the clock

A counterclockwise unit square has signed area +1. Traversing it
clockwise gives −1. Both make the lamp go dark. Now give either
recorder exactly the same additional counterclockwise circuit.

| First circuit | First lamp | Total area after the probe | Final lamp |
| --- | --- | ---: | --- |
| Counterclockwise | Off | 2 | Off |
| Clockwise | Off | 0 | On |

The walker is home at each reading. The first circuits have the same
length, the same counts of each move and the same public answer. The
second circuit exposes a distinction every correct recorder had to
keep. The argument needs no knowledge of the corner where the circuit
began. It does require a shared convention for the four directions.

## The exact claim

For any positive integer m, replace three by m. Give a deterministic
device one prepared state, four arbitrary fixed state transitions and
a binary display that depends only on its current state. It receives
no coordinates, duration, step index, prior output tape or return
signal. Only the output on closed walks is constrained, including the
empty walk. Walks may retrace, cross themselves and wind repeatedly.

Signed area is the sum of x times the vertical increment along the
walk. Overlapping traversals count with their orientation. If a path
with displacement (x,y) and area integral a is followed by one with
displacement (u,v) and integral c measured from its own start, the
combined integral is a + c + xv.

* The exact minimum is m² states. Even distinguishing zero signed
  area from every nonzero area, without a modulus, requires unbounded
  memory.
* At equality the full state can be labelled by two indices with m
  values each. Every closed walk preserves the first and adds its
  signed area modulo m to the second. This holds from **every**
  internal state. The labels need not be physical subregisters.
* Two closed walks from the same state end in the same state exactly
  when their areas agree modulo m. Reversing a loop changes its final
  state precisely when m does not divide twice its area.
* Repeating a unit square returns the full state after n circuits
  exactly when m divides n. Immediate backtracking always restores
  the previous state. No invertibility was imposed on the four gates.

The clock measures net signed circulation. Retracing a loop cancels
its contribution. There is no implied monotone time or irreversible
record.

## A device meeting the bound

Keep two residues h and z, initially zero. East adds one to h and
west subtracts one. North adds h to z and south subtracts h. The
lamp is on when z is zero. Every gate is reversible. The first
residue stores just enough position information for the vertical
moves to change the second. Translating the starting horizontal
position adds a constant times the net vertical displacement, which
vanishes on return.

## Why erasure cannot save a state

1. **Remove transients.** Among states reached from preparation by
   closed walks of area zero, choose one from which the fewest such
   states are reachable. Call it b. Every closed zero-area excursion
   from b can be followed by another returning to b. Otherwise the
   set would become smaller. The device still answers correctly from b.

2. **Compare paths that meet.** If two paths from b reach the same
   internal state, follow the geometric reverse of the second. For
   the second history that makes a zero-area closed walk. Follow it
   with the restoring excursion from step 1. The same suffix works
   for the first history because the recorder is deterministic. This
   produces a register return with displacement equal to the difference
   of the two displacements. If they were equal, their areas must agree
   modulo m. The reverse moves themselves need not undo the gates.

3. **Restrict displacements.** Suppose two paths return the register
   to b with displacements (x,y) and (u,v). Run them in either order.
   The two histories end at the same position and register state.
   Their integrals differ by xv−uy, so m must divide that determinant.

4. **Pack m positions.** Let k be the least positive horizontal
   displacement with zero vertical displacement returning the register
   to b, capped at m. Lay out m positions in rows of width k, starting
   at (0,0). Different rows cannot share a register state. Otherwise
   step 3 applied to their difference and (k,0) gives a nonzero
   multiple of m of magnitude less than m. At k = m there is only
   one row. Within a row, an overlap contradicts minimality of k.

5. **Pack m areas per position.** Before reaching each chosen position
   insert a rectangle of area 0 through m−1. Step 2 separates all m
   possibilities. At m² states these paths exhaust the device.
   Appending a closed walk preserves the position label and translates
   the area label. This gives the clock and forces inverse gates.

One extra state suffices to break the last inference. Add a second
encoding of the origin, used initially. Give it the same display and
successors as the original origin. An east step followed by a west step
now reaches the old origin. Both encodings are reachable and every first
move merges them, while the lamp stays correct for every closed walk.

## What the task changes

The [three-branch example](META_LOOP.md) records order with a specified
starting point. A different task asks only for the orientation of a
single unit square from any corner. With inverse moves, five states
suffice for that weaker task. On residues modulo five take east to
add one and north to double. From zero the two orientations reach
{1,3} and {2,4}. Exhaustive enumeration rules out up to four states
for this one-square test. Those five states do not solve the
all-walk problem.

The [return experiment](VERDICT_RETURN.md) can bring an entire apparatus
back to its initial state. Here only the walker's position is required
to return. The recorder can still change. Keeping a distinction about
the past requires some physical state left different at the end.

[Lean](LoopArea.lean) proves the bound, attainment, equality structure,
clock, reversal criterion, spare-state example and impossibility of
the exact zero test. See `minimum`, `phase`, `compare`,
`forced_reversal` and `lap_clock`. The [executable checks](test_loop_area.py)
compare the [meter](loop_area.py) with a separate shoelace calculation
on 5,341 closed walks through length eight. The five-state comparison
is a separate finite search.

~~~sh
sh atlas/check-loop-area.sh
sh atlas/check-tests.sh -p 'test_loop_area.py'
~~~
