# Reversible memory before a public update

The proposal is that a correlation can change which response is available
while the public record remains fixed. Model metatime by a relation between
configurations along a reversible path. The path carries adjacency and a
chosen traversal, with no durations, external tick or preferred direction.
This still assumes a path. A static set of configurations alone does not
choose one.

## Three hidden responses

Consider two closed excursions A and B of an internal control, both
returning to the same setting. Over that setting are three hidden responses
L, C and R. A exchanges L and C. B exchanges C and R. All internal moves
leave a separate public register fixed. This is a choice of model, not a
consequence of multistability. It can be realised as a three-sheeted
graph cover of two loops sharing a vertex, with these permutations
matching the endpoints of the lifted edges.

Start in C. Read each word left to right. Each uses two of each excursion.

| Path | Hidden result | Response to the same blank probe |
| --- | --- | --- |
| A A B B | C | C |
| A B A B | R | R |
| B A B A | L | L |

Reversing the second path gives the third. Concatenating the two restores
the starting state for every branch. Opposite paths separate even though
their public readouts are identical throughout. The endpoint permutation
of a lifted loop is called holonomy.

The probe leaves the hidden branch unchanged. Depending on L, C or R,
it applies A, the identity or B to a separate target. A fresh target
prepared in C displays the branch. Reusing the same target twice undoes
the response. Thus reuse has a concrete resource requirement. No
irreversible registration or energetic saving has been derived.

## A distinction for code formation

A reversible loop permutes a prepared state. It cannot drive every unknown
initial branch into the same selected branch while leaving the rest of the
system identical. If the recorded branch is fixed and the full map remains
invertible, the remaining degrees of freedom must distinguish all three
old branches. [MetaLoop.lean](MetaLoop.lean) checks this statement and
the loop, silence and probe identities. Retention here means invariance
under the probe. Robustness to noise needs separate dynamics.

## What could distinguish this from ordinary memory?

[Ravelet and colleagues](https://arxiv.org/abs/physics/0409112) report
history dependence under laboratory driving. Their experiment does not
identify a reversible hidden loop or a separate temporal regime. The
measured circulation in that work is itself observable.

For a candidate fluid or biological system specify which record is held
fixed. Calibrate two distinct reversible perturbations independently, then
compare matched counts, reversed order and concatenated cancellation.
Blind the final probe to the path label. Test the full transition tables
from each starting branch and the effect of repeated probes. If preparations
converge to one branch, look for information about the old branch elsewhere.
Even a perfect match would establish a response law compatible with
ordinary hidden-state memory. To distinguish metatime empirically requires
a prediction that an ordinary-time implementation cannot share.

[Which tasks force reversible memory?](LOOP_AREA.md) removes the fixed
starting corner and asks a single yes-or-no question on every closed
grid walk. At minimum capacity, even a designer allowed to erase
information must implement inverse moves and a cyclic area register.
