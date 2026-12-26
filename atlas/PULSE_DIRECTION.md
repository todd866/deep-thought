# Can a clock tell a computer which way to run?

Take two chains with the same connections and the same reversible update.
At every site on the second chain, exchange the initial 0s and 1s. Leave
the program, tape and coupling unchanged.

**Every blank, every agreement and every disagreement in the source
history is preserved. The tape moves two cells to the right in one
system and two to the left in the other.**

This holds even for comparisons between different places at different
times, through the entire past and future. One absolute bit at any
named site of the initial preparation settles which history it is.
An observer who can inspect the tape directly can of course see its motion.

## A concrete case

Use the [finite exchange network](PULSE_ECHO.md) with three edges,
numbered 0, 1 and 2, and start a pulse at edge 0. The two stored layers
at each edge are the older and the current symbol. The light is on when
edges 0 and 1 both alternate between two nonblank bits and their current
bits differ.

| Initial older layer | Initial current layer | Lit states in one period | Program steps | Final tape head |
| :---: | :---: | :---: | :---: | ---: |
| 011 | 000 | 6, 7, 8 | forward, forward | +2 |
| 100 | 111 | 6, 7, 8 | backward, backward | −2 |

The head starts at 0. Both sources return exactly after 28 updates.
For the first chain the signed readings during the lit states are
+1, −1, +1. The second chain supplies the opposite signs.

## Which physical distinction matters?

The previous coupling applied a supplied program step P whenever the
light was on. Reversing the motion of the source kept that light on
and could keep advancing P. Here the coupling reads one more bit.

1. On a dark state set the sample to zero. When lit, use +1 for a
   current 1 on edge 1 and −1 for a current 0.
2. On a transition from x to y, add the samples at x and y. Call this
   integer g. Both states are available in one update of the joint rule.
3. Advance P for +1, undo P for −1 and leave the program alone for zero.

Consecutive lit states have opposite signs. Their contributions cancel,
so the only actions occur on entering and leaving the lit interval.
The rule uses no external phase index, distance or cycle counter.

Swapping the source layers reverses its motion. The signed sample
changes sign under that swap, so the command on the reversed transition
is −g. Run for any number of updates, swap the source layers **without
touching the program memory**, then run for the same number again.
The memory returns to its initial value and the source ends at the
layer-swapped starting state. This works for every legal source state
and any supplied program permutation.

## Where the two steps come from

The [network conditions](PULSE_ECHO.md#why-the-source-repeats) permit
branches and mergers. Let the last level be D ≥ 2 and read one edge at
level 0 and another at level 1. Initially each level-zero edge repeats
its current bit and the others alternate. Write b for the initial
current bit at the level-one reader.

The period is 8D + 12. Exactly one of its two halves has a lit interval,
from state 6 through state 4D relative to that half. The interval has
odd length 4D − 5. Its first and last signed samples therefore agree.
Both commands are +1 for b = 0 and −1 for b = 1. After k periods the
program has applied P to exponent +2k or −2k. The [two-lane
writer](EXCHANGE_ROTOR.md) exchanges the corresponding sequence of tape
cells. A program whose square is the identity cannot distinguish these
commands by its state at cycle boundaries. The tape can.

## Two different limits on observation

**The light alone.** Playing the light history backwards gives the
same history shifted by half a period. Any integer measure of direction
that is independent of the chosen origin and changes sign on reversal
must be zero on this history. Even with a fixed origin, changing just
the two observed initial bits together preserves the light history and
reverses the net command. In a finite network with preparation weights
symmetric under this change, any selection based on the entire light
history still has zero weighted net displacement.

**All comparisons.** Give the observer every blank position and the
answer to every question of whether two source symbols agree. In this
binary preparation family that leaves exactly the original bits and
their global complement. To see the upper bound, compare every initial
bit with a single reference bit. Either choice of reference fixes all
the others. Both choices really are possible because exchanging the
bit labels commutes with the microscopic update and its inverse.

The ambiguity is elementary for binary labels. The point of the
construction is that the unresolved distinction controls an actual
memory operation. The coupling must physically distinguish the two
values. Exchanging the labels of the detector as well would amount to
a change of notation. The model supplies the coupling, program and tape.
It gives no preference to either direction in a symmetric ensemble and
does not derive dissipation or a cosmological arrow of time.

## Verification

[Lean source](PulseDirection.lean) includes `light_obstruction`, `rewind`,
`commands`, `tape`, `no_bias`, `exact_ambiguity`, `one_anchor` and
`paired_tapes`. The [raw exchange tests](test_pulse_direction.py) check
the microscopic transitions independently. Run from the repository root.

```sh
sh atlas/check-pulse-direction.sh
sh atlas/check-tests.sh -p test_pulse_direction.py
```
