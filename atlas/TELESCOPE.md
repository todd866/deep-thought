# One space, no finite repair

Every compact region admits a consistent phase assignment. No single assignment
works everywhere, even on a finite cover. The price of fitting larger regions
is visible if we track winding on the **same initial loop**.

## Construction

Nest copies of the open solid torus S¹ × D (open unit disk) by the map
F(z,w) = (z²,z/2+w/4). The two possible roots have disjoint image disks,
and the derivative is invertible. These open embeddings give a smooth
three-manifold by increasing union. Any two points lie in one Hausdorff
stage, the countably many stage bases give a countable base, and any compact
subset lies in one stage. For related winding constructions see
[Conner, Meilstrup and Repovš, section 3](https://arxiv.org/abs/1212.0128).

Glue circle fibres so a section has local phases satisfying
f_i(z,w) = z^{b_i} f_{i+1}(F(z,w)), where b_i is one at indices 1,2,4,8,...
and zero elsewhere. Compose these transitions for longer overlaps.
The image core winds twice, since its disk coordinate contracts away.
Taking winding gives x_i = b_i + 2 x_{i+1}. Conversely the phases z^{x_i}
realise every integer solution. Each stage has a trivialisation.

On a d-sheeted cover multiply the local phases over the d lifts of each
point. The product is continuous by local triviality and independent of
ordering. Its winding must solve the same equations with d b_i. This fails
for every positive d. Even on the base, any attempted family of phases
has arbitrarily late seams where the ratio of the two sides has nonzero
winding on the core, hence hits −1 (a punctured circle is contractible).

## What a finite observer can test

For n equations the initial winding is fixed modulo 2^n to
R = sum of 2^i b_i for i < n. Back substitution realises every such value.
The minimum absolute winding is min(R,2^n−R). It grows without bound
because both zeros and ones recur. Any fixed winding budget eventually
fails. For instance 8 equations need at least 22 turns and 16 need 278.
A finite sample alone can always be matched by a stream that becomes zero
and has a global section. The proof uses the infinite tail rule.

[Telescope.lean](Telescope.lean) verifies the recurrence results, including
arbitrarily late failures, and solvability over every field and every finite
commutative ring even for the entire stream. Those coefficient changes
relax integer winding. The manifold and cover arguments above are on paper.
[telescope.py](telescope.py) computes the finite diagnostics.

This noncompact example separates dimension from global coherence. Its
sparse rule has a short description. Unbounded winding alone implies
neither unbounded independent information nor a physical energy cost.
