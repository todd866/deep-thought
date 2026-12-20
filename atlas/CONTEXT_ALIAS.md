# How cheaply can opposite answers share a representation?

At the [minimum cost](RIGID_GEOMETRY.md), opposite contexts sit at opposite
corners of a cube of coefficient vectors. At only 2/√N relative excess cost
they can have identical context vectors. Here N = 2ⁿ and n ≥ 1.

For 20 questions and unit margin the optimum is 40,960. A model costing
41,040 can give the same vector to all-yes and all-no. All answers are
correct with their original margin. The mixed coefficients carry the
distinction. A reader restricted to the context vector loses it.

## Exact cost of a prescribed grouping

Partition the words into classes and require the context vector v to be
constant within each class. Extra coincidences across classes are allowed.
For each class form the bitwise OR of its members. Let D count all the
no entries that become yes under this replacement, summed over all words.
Then the minimum mixed cost H = Σᵢₓ ‖hᵢₓ‖² across arbitrary normal dimensions
is exactly 2γD, attained in n normal directions.

If a class has a yes at i, the shared pure dot product for i must be at
least γ. Every no in the same class therefore needs a squared correction
of at least 2γ. Conversely take the optimal orthogonal question vectors
and use the cube vertex for the class OR. Correct precisely the changed
bits with squared norm 2γ. All context vectors retain their original norm.

## What near-optimality guarantees

Let r = √N. Combining this argument with the [full cost bound](FULL_CURVATURE.md)
sandwiches the minimum excess over the unrestricted optimum between

    4γ(1−1/r)D ≤ minimum excess ≤ 4γD.

The full cost bounds need not coincide. Only the mixed cost is exact here.
Merging the two opposite words while leaving all others alone gives D = n.
The relative cost of that construction is 2/r, which tends to zero.

At most one word per class equals its OR. Thus D ≥ N−C for C classes.
Taking the classes to be the actual equal-vector groups gives

    distinct vectors ≥ N − (F−Fmin)/(4γ(1−1/r)).

At n=20 and cost 41,040 this ensures at least 1,048,556 distinct vectors
out of 1,048,576 while still permitting a collision between opposites.
The result concerns exact equality. It does not bound the number of pairs
closer than an experimental resolution.

[Lean](ContextAlias.lean) checks the bounds, construction and opposite-word
example under the algebraic Gauss model. Run `sh atlas/check-context-alias.sh`
and `sh atlas/check-tests.sh -p 'test_alias_cost.py'`. Tests include all
4,140 partitions of the eight three-bit words.
