# How much geometry can an interaction table encode?

Take two finite sets of coordinate axes, one for questions and one for
contexts. Ask for the sign of sectional curvature at the origin on every
plane spanned by a question and a context. A smooth quadratic graph can
realise any such Boolean table with one normal direction if every pair may
have its own coupling. Forbidding mixed derivatives can make the minimum
normal dimension arbitrarily large.

## Model and proof boundary

Write a graph over coordinates xᵢ,yⱼ with d extra height coordinates. Its
vector of heights is

    ½ Σᵢ uᵢ xᵢ² + ½ Σⱼ vⱼ yⱼ² + Σᵢⱼ hᵢⱼ xᵢ yⱼ.

At zero the tangent axes are orthonormal and the height directions normal.
The Euclidean Gauss formula gives Kᵢⱼ = uᵢ·vⱼ − ‖hᵢⱼ‖².
The same graph gives a Gaussian mean model with identity covariance.
The graph interpretation is on paper. [Lean](CurvatureTable.lean) starts
from the displayed Gauss expression and verifies the following statements.

* With h zero, the minimum d is precisely the sign rank, defined as the
  smallest dimension of a strict inner-product sign representation.
* Take n questions and all 2ⁿ binary words as contexts. Question i reads
  bit i. The minimum is n. Any linear dependence among the question vectors
  would be contradicted by the word whose signs agree with its coefficients.
  Coordinate basis vectors attain the bound.
* If every component hᵢⱼₖ factors as aᵢₖ bⱼₖ, its square contributes one
  more separable term. This forces 2d ≥ n for the same table.
* With arbitrary h, set all pure coefficients to 1 and each mixed entry
  to 0 or √2 in one dimension. The curvatures are exactly +1 and −1.

The last graph uses n+2ⁿ tangent dimensions for this example and allows
n·2ⁿ mixed entries. It saves normal dimensions while leaving substantial
information in the interactions. No inference about physical space follows.
Sign rank is established mathematics, see [Alon, Moran and Yehudayoff](https://www.ias.edu/sites/default/files/math/csdm/14-15/AlonMoYe2014.pdf).
This is a model calculation with no priority claim.

## What separated observers must communicate

[CurvatureChannel.lean](CurvatureChannel.lean) treats a different decision
in the [two-saddle model](GLOBAL_FISHER.md). One observer holds angle a,
the other holds π/6+b, with a,b in [0,π/6]. Each coefficient row is half
a unit vector at its angle. The trace is 1/4. The Gram determinant is
sin²(π/6+b−a)/64. A negative point exists in the closed parameter disk
of squared radius 96 exactly when a < b.

Thus a deterministic one-way sender must distinguish all a for perfect
answers. Even interactive transcripts with a final answer and the stated
rectangle property must distinguish every diagonal pair. This is the familiar
comparison lower bound applied to a geometric predicate. For an asymmetric
promise excluding 0 < b−a < δ, the exact one-way alphabet size becomes
floor(π/(6δ))+1. Sending the bin suffices. Grid points δ apart force
distinct messages. These limitations concern deterministic exact answers
under the given promise, with no claim about randomised approximation.

The [correction feature theorem](CORRECTION_FEATURES.md) sharpens the product bound to 2d ≥ n+1 for d < n and positive margin.

## Research target

For a bounded coupling norm, a required nonzero sign margin and a limit
on independent mixed features, bound the number of stable answer patterns
across different planes. Determine which bounds survive a rotation of the
observation axes and which require the original physical partition.
A convincing result must charge for the interaction table and separate
representability from the communication required to evaluate it.

Run `sh atlas/check-curvature-table.sh`, `sh atlas/check-curvature-channel.sh`
and `sh atlas/check-tests.sh -p 'test_curvature_channel.py'`.
