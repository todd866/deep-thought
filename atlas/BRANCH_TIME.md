# A reversible calculation that tells time

Take 256 bits at the leaves of a complete binary tree. Every internal
node has three possible states, blank, zero and one. Start all of
them blank. The task is to say whether the number of ones is odd.
No waiting time, finishing time or oscillation period is prescribed.

**The root first answers after eight updates. Four registers on a
single branch give the elapsed count modulo sixteen.** Reading just
whether each register is blank suffices. The bits stored at the
leaves can be changed arbitrarily without changing the clock.

| Updates | Height 8 | Height 4 | Height 2 | Height 1 |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 0 | 0 | 0 |
| 1 | 0 | 0 | 0 | 1 |
| 3 | 0 | 0 | 1 | 1 |
| 7 | 0 | 1 | 1 | 1 |
| 8 | 1 | 0 | 0 | 0 |
| 13 | 1 | 1 | 0 | 1 |
| 16 | 0 | 0 | 0 | 0 |

A 1 in this table means a value is present. The value itself can
be either zero or one. Height is measured from the leaves.

## The physical assumptions in the model

Leaves hold their input bits. In one synchronous update each internal
node changes its own state according to its old state and the two old
child states. Use the same gate everywhere. For each fixed pair of
child readings the gate must permute the parent's three states. There
is no additional local storage, control signal or step number.

Here is a gate that works. If either child is blank, do nothing.
Otherwise compute the XOR of their readings and exchange blank with
that answer, leaving the other state fixed. To reverse a whole step,
restore the children before undoing their parent. Lean verifies the
inverse even on configurations outside the intended preparation.

An input can affect a node at most one edge farther up per update.
At height d, through step d−1, all inputs give the same local state.
Flipping one leaf reverses the required answer, so even a rule allowed
to pick a different finishing time for each input cannot safely answer
earlier. The example attains this bound for every input. The lower bound
allows arbitrary local memory and rules varying with height and step
in the relay family defined in [BranchTime.lean](BranchTime.lean).

## What the task forces

The exchange rule might seem to put the oscillation in by hand.
[BranchRule.lean](BranchRule.lean) allows **any** uniform gate that
permutes the three parent states for each child pair. It asks only that

* for two leaves, an answer eventually appears, and every nonblank
  reading through step two is correct,
* for four leaves, every nonblank root reading through step three
  is correct.

These checks range over every input. Together they force the same
readings for every height and every later step on the stated preparations.

For two fixed child bits, a gate leaving blank unchanged could never
answer. It must write the correct bit. On the next update it cannot
write the same bit again because its action is one-to-one. A wrong
answer is forbidden, so it returns to blank. With two blank children
it must preserve blank because both answers are possible. On the
four-leaf tree the children are blank again at step two while the
parent holds a correct bit. At step three that bit must stay put.
This fixes all cases the prepared tree visits. Gates can still differ
on inputs with only one child blank.

## Why the binary digits appear

At each height every register is occupied or blank together. When
occupied it holds the parity of its own leaves. Write a(t,d) for the
occupancy bit at step t and height d. Leaves stay occupied. Higher
levels start blank. A node toggles when its children are occupied, so

$$
a(t+1,d+1)=a(t,d+1)\mathbin{\mathrm{XOR}}a(t,d).
$$

This is Pascal's recurrence modulo two. The occupancy is the parity
of the binomial coefficient $\binom{t}{d}$. At height $2^r$ it is
exactly bit r of t. The least positive period of the root reading is
the smallest power of two strictly greater than d. For instance, the
first answer moves from step seven to step eight when the tree grows
from 128 to 256 leaves, but the observable period doubles from eight
to sixteen.

Through the first answer, the full state determines both the input
and the age. Yet two inputs with identical parity have exactly the
same root record forever. The leaves retain the original input
throughout. This is a model of access to a retained distinction,
without a separate mechanism for learning or erasing it.

## Where the conclusion breaks

Let a bit have two distinct internal states that display the same
value. With five states in all, a gate can cycle blank → first copy
of the answer → second copy → blank. Hold the other two states fixed
and do nothing if a child is blank. This is reversible and already
gives a period of three at height one. The first answer still arrives
at the earliest possible step. The [finite tests](test_branch_time.py)
check this control through height three. It is separate from the Lean
theorems.

The [earlier first-answer model](FINISH_TIME.md) supplied a minimum
wait. Here the separation between stored information and its reader
sets the wait. The computation supplies a readable rhythm under the
given geometry, synchrony, preparation and memory constraints. The
model still presupposes ordered synchronous updates. It does not
derive physical time or its direction.

## Verification

The two Lean checks audit the named theorems and their axioms. The
[simulator](branch_time.py) and tests check inversion on unrestricted
ternary states through height two, timing and parity on all inputs
through height three, clock bits through height nine, and the 7,776
gate tables on the five relevant child pairs.

```sh
sh atlas/check-branch-time.sh
sh atlas/check-branch-rule.sh
sh atlas/check-tests.sh -p 'test_branch_time.py'
```
