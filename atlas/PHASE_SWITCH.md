# Same wiring, same visible phases, every reversible program

Take eight labels and a fixed ordered sequence of 28 switches. Each switch
has its own pair of binary phases. Equal phases leave the label alone.
Opposite phases exchange two specified labels. The switch reads the pair
without changing it.

All 40,320 permutations can run on that one sequence, even if an observer
prescribes the first phase of every pair in advance. The observer can see
the entire wiring and those 28 phases and still rule out **no permutation**.
Seeing both phases at every switch determines the program. Seeing a second
phase against a known first phase also reveals that switch's setting.

## Why it works

For n labels use n(n−1)/2 switches. Pick a label x. The first row offers
a swap of x with each remaining label. For target permutation p, enable
only the swap with the unique y satisfying p(y) = x. Leave the row idle
if y = x. The remaining task is p composed with this swap, which fixes x.
Recurse on the other labels. Rows have lengths n−1, n−2, …, 1.

Flipping both phases of any pair preserves its action. This lets us
set the first phase arbitrarily while keeping the compiled program.
The construction uses independently writable pairs. Sharing oscillators
between switches could constrain which settings can coexist.

The order matters. Starting at 0, swapping 0 with 1 and then 1 with 2
produces 2. Reversing the order produces 1. Concatenation implements
composition. This gives the elementary categorical interpretation of
programs as arrows on one object, with an empty program as identity.

## Scope

This is a finite switching construction using the familiar decomposition
of permutations into swaps. It makes no optimality or novelty claim.
The [pair latch](PHASE_PAIR_LATCH.md) supplies motivation for a relative
bit. Here the stored pairs are inputs. Their spontaneous formation,
retention under noise and physical cost of rewriting remain open.
The construction assumes neither continuous oscillator dynamics nor
unbounded memory. Universality means all permutations on a chosen finite
set. It does not imply Turing completeness.

[Lean source](PhaseSwitch.lean) proves the wiring and size in `fabric`
and `universal`, the joint guarantee in `sameRecord`, phase freedom in `gauge` and `hidden`, and composition
and its order witness in `append`, `chain` and `orderMatters`.
Run `sh atlas/check-phase-switch.sh` from the repository root.
