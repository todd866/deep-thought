# One bit restores prediction when the two folds are unnamed

On a cycle of odd length N ≥ 3, suppose the static structure supplies
two reflections K(x) = −x and J(x) = 1−x. A snapshot can distinguish
positions only up to relabellings preserving the unordered pair of
reflections. Observations arrive one step apart along T = JK, which
adds one. We ask what a snapshot can predict without a phase reference.

**The full snapshot needs exactly one retained bit to predict the next
snapshot.** In fact every invariant snapshot that can predict its own
next value without memory must be constant. This holds for both prime
and composite odd lengths.

For N = 7 the snapshot stream can be labelled

    A B C B A D D   A B C B A D D ...

At B the next letter could be C or A. Save zero for A or B, one for
C or D. Then B after a saved zero goes to C and B after a saved one
goes to A. The same rule for saving the bit works at every position.

## What the geometry supplies

A relabelling preserving K and J separately must commute with the step.
It translates by c with 2c = 0. For odd N only the identity survives.
If the two reflections may exchange roles there is also x ↦ b−x, where
2b = 1 modulo N. The full snapshot is the unordered set {x,b−x}.
An invariant readout identifies reflected phases. Predicting its own
successor then forces equal values two steps apart, hence everywhere
on an odd cycle. The full snapshot itself has a collision with unequal
successors, so one memory state cannot suffice.

## How to save one bit before seeing the next frame

Reindex x by u = bx − b(1+b²) modulo N. Reflection sends the least
residue u to N−1−u. These have the same parity because N is odd.
So the parity is available from the snapshot alone. Two steps advance
u by one. Two possible predecessors of the same current snapshot differ
by two steps up to reflection. Their bits differ unless the increment
wraps from N−1 to zero, where the two possible current phases coincide
under reflection. The saved bit and current snapshot identify the phase
in the chosen forward convention. Updating memory uses only the current
snapshot. The map on reachable augmented states is a cycle.

The formal decoder uses an inverse on the finite set of valid pairs.
It assumes a known model, exact observations and a consistent order of
steps. The bit counts persistent history, excluding the current sensor
value and fixed decoder. Swapping the folds reverses the convention.
There is no inference of an absolute time direction, a spontaneous
symmetry breaking event, or a cost of writing the bit.

[Lean](FoldMemory.lean) and [independent tests](test_fold_memory.py).
Run `atlas/check-fold-memory.sh` and `python3 -B -m unittest atlas.test_fold_memory`.
