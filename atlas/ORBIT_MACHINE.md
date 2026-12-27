# The cost of remembering what would have happened

Two machines show the same clock readings. Their registers both read
zero, lap after lap. One runs the identity program. The other swaps
one and two and leaves every other value alone. Nothing in that run
can distinguish them, however long we watch.

Turn each register forward one place at a lap boundary and let the
same programs run again. One machine now shows one. The other shows
two. **The ability to answer a question about an unvisited input has
an exact memory cost.**

[What does one unused choice cost?](ORBIT_CLICK.md) treats the
intermediate case where the dial may be turned just once, at any
lap boundary.

## A single autonomous law

Choose a permutation p of k values and an initial value x. After
preparation the same deterministic tick runs indefinitely. Every
L ticks the register must read the next value in the sequence

    x, p(x), p(p(x)), ...

A separate clock signal is common to all runs. It has primitive
period L, so every two phases differ at some future reading. The
signal may be binary. A machine may share its clock, program and
register storage. Even machines with irreversible updates are subject
to the following minima.

| Required behaviour | Minimum joint states |
| --- | ---: |
| Reproduce the prepared run forever | L × Σ from r = 1 to k of k! / (k−r)! |
| Also resume the same program after turning the register dial | L × k × k! |

The dial advances the register cyclically by one. It can be applied
repeatedly at a chosen lap boundary. Its repetitions are interventions
between ticks. The lower bound only needs one such occasion, with a
choice of how many places to turn. Both minima are attained by
reversible machines.

## What has to survive

**Replay.** If x lies on a cycle of length r, its entire future is
determined by an ordered list of r distinct values starting at x.
Every such list occurs. Extend it to a permutation by fixing everything
outside the list. This gives k! / (k−r)! possible lists of length r.
Cyclic shifts count separately because the first value matters. A
machine can store only this list and rotate it each lap. Its loader
is allowed to depend jointly on p and x. Consequently it may discard
every cycle the input never visits.

**Reuse.** At a boundary, agreement of two machine states forces
agreement of their register values. Turn both dials to any desired
input. The next readings give the two programs' actions on that input.
Agreement for all choices forces the entire permutations to coincide.
The device can attain the bound by retaining the program and current
value. One dial click suffices for the opening example.

**Between readings.** Distinct clock phases cannot share a state
because their future clock signals differ. Within a phase, advance
to the next boundary. The cycle rotation is invertible. So is the
stored permutation on its inputs. Two distinctions required at the
beginning of a lap cannot be silently merged in the middle. This
explains the factor L without assuming a physically separate clock.

## From compass moves to a machine that chooses its own moves

The [area processor](AREA_PROGRAM.md) previously took its program from
the choice of plane at each move. Here a fixed table assigns a route
to each permutation. A stored program label and the current phase
select one move. Every tick updates the actual processor and advances
the phase. A single initial preparation suffices for arbitrarily many
laps. At a boundary the optional dial changes only the register.

For fixed program and phase each partial route maps distinct starting
values to distinct current processor states. There are exactly k such
states. Counting the entire processor state space again would include
configurations unreachable from the legal preparations. The active
subset has exactly L × k! × k states. Reversing a tick uses the previous
phase to select the inverse move.

This count concerns **dynamic states**. The transition table is fixed
hardware. Its size, the effort to prepare the system, and energy and
fault tolerance are separate costs. The proof assumes a succession of
ticks and a chosen sample boundary. It does not explain the physical
origin of succession.

## A clock test that changes the answer

At modulus three, each frame takes 16 moves. Sample the zero-area
lamp after every move, including away from home. Every frame produces
the same binary string, `1001111110000111`. Without a marker, no number
of identical frames makes the longer program period readable from
the lamp alone. The L factor for a full program would need another
justification.

Append an east–west pair once per program. It restores the processor
and appends `11`. In the circular signal the pattern `0000111111`
now occurs exactly once. Only the final group of four zeros has six
ones after it. This identifies the lap and proves the marked signal
has full period for any positive number of frames.

| Values | Frames | Marked period | Replay states | Reusable states |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 6 | 98 | 6,272 | 9,408 |
| 8 | 35 | 562 | 61,595,200 | 181,278,720 |

These minima are for the stated signal and lap length. A different
instruction set or shorter period changes the cost.

## Evidence

[OrbitMachine.lean](OrbitMachine.lean) proves both lower bounds, matching
reversible implementations, the cyclic intervention and the correspondence
between abstract and routed states. See `replay_min`, `identify`,
`reusable_min`, `routed`, `routed_laps` and `routed_count`.
[OrbitRoutes.lean](OrbitRoutes.lean) connects the area compiler to that
construction. Its `autonomous` theorem executes one signed move per tick
and covers every lap. Its existence proof leaves the common program
length unspecified.

The binary marker argument and the shorter compiled lengths are
separate from the Lean proof. The [executable controller](orbit_machine.py)
uses the [finite search](area_program.py). The [tests](test_orbit_machine.py)
enumerate all four-value reachable states in both regimes and check
every reverse move. They check the cycle count through seven values
and the marked and unmarked signals at selected sizes through eight.
The eight-value state counts are calculated from the formulas.

~~~sh
sh atlas/check-orbit-machine.sh
sh atlas/check-orbit-routes.sh
sh atlas/check-tests.sh -p test_orbit_machine.py
~~~
