# A permutation can hide two turns from 286 of 290 comparisons

Index the cycle by positions `t = 0..144` with original label `8t mod 145`.
Reverse positions 1 through 17 by sending t to 18 − t there. Leave
every other position fixed. This permutation visits every label once.
Applying the same permutation twice restores every label.

The new sequence takes 127 steps of +8, 16 of −8 and two of −9.
All three increments have the same length in the six-phase metric.
All 145 consecutive distances match. Among the 145 two-step distances,
only those starting at positions 0, 16, 17 and 144 change. These are
labels 0, 128, 136 and 137.

The signed first-phase sum drops from 1160 to 870 grid units.
Under the [shortest-arc convention](HIDDEN_STEPS.md), winding drops
from eight to six. The inverse here acts on discrete labels. We have
not established physical reversibility of a continuous trajectory.

## Why four failures are necessary

Consider any permutation preserving every consecutive distance.
Each increment lies in {8, −8, 9, −9}. A change of increment forces
a two-step comparison to fail by the [rigidity argument](RIGID.md).

If opposite directions occur, the cycle must enter and leave each
of them. These four boundaries are distinct because reversing in
one step would revisit a label. Otherwise there are at most two
directions. If both occur, their difference is ±1 or ±17, invertible
modulo 145. Closure forces the number of steps in the second direction
to be divisible by 145, impossible if both occur. A constant direction
gives one of the [580 symmetries](TWIST.md).

Thus four is sharp for permutations outside the symmetry family
that preserve all consecutive distances. The example identifies a
particular set of four missed comparisons. It does not show that
omitting any four would have this effect.

[Lean proof](WindingFlip.lean) · [Verification script](check-winding-flip.sh)
