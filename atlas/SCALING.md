# The square law is sharp across system sizes

In the [simplex model](SIMPLEX_COST.md), fix a target fraction 0 ≤ ρ < 1
of the available reduction in squared mixed derivatives. The largest
constant c such that every qualifying system satisfies

    d > (n − 1)c

is **exactly ρ²**. Here n ≥ 2 counts questions and d counts normal
directions. The bound holds at each positive separation allowance in the
model. The [Lean theorem](Scaling.lean) called `threshold` tests constants
against constructions that work for every allowed margin and separation.

At 90%, this gives a sharp coefficient of 81%. The [1,000-question
interval](SHARED_FRAME.md) remains 810 to 880. The stronger [uniform limit theorem](UNIFORM_SCALING.md) now proves
convergence of the minimum ratio to 81% along every sequence of growing
sizes with positive allowed separation. The exact finite optimum remains open.

## What is being optimised?

The direct readout is linear and cannot expand Euclidean distances. All
binary words must meet curvature margin γ. Charge the n words that each
contain one no. Their vectors have diameter at most √2 δ for 0 < δ ≤ 2γ.
The collapsed cost is 2γn and the optimum saves nδ. Retaining fraction ρ
means spending at most n(2γ − ρδ). This leaves the magnitude of a shared
offset unconstrained. No thermodynamic cost or physical dimension is inferred.

## Why the bound can be approached

[RankSavings.required](RankSavings.lean) gives the lower bound.
[Scaling.sharp](Scaling.lean) constructs a system above any requested size
with d/n smaller than ρ² plus any positive tolerance.

Choose powers of two q and m, and an integer r ≤ q. Select r columns of a
normalised q by q Walsh matrix. The squared length of each truncated row
is A = r/q. Create q orthonormal bases on tuples of length q with entries
in an m-element set. Basis s applies an m by m Walsh transform only in
coordinate s. Two different bases have absolute overlap at most 1/m
because two coordinates each contribute a factor of 1/√m.

Pair each truncated row with its own basis by tensor product. The resulting
matrix has orthonormal columns, squared row lengths A and off-diagonal
inner products bounded in magnitude by ε = 1/m. The model uses

    n = q m^q       d = r m^q + 1.

The last direction supplies a common offset. The construction works when
0 < ε < min(A,1) and

    ρ² (A + ε) ≤ ((1 − ε)(A − ε))².

For fixed A > ρ² this eventually holds as m grows. Choosing A just above
ρ² establishes sharpness. The explicit Lean example `example90` uses
q = 16, r = 13 and m = 2048. It retains 90% at d/n = 13/16 + 2⁻¹⁸⁰.
Its 2¹⁸⁰ questions make it an existence proof, far beyond a practical simulation.

## Verification

Run `sh atlas/check-scaling.sh` to check all four modules and audit their
public theorem axioms. [FlatWalsh](FlatWalsh.lean) builds the matrices by
doubling, [SpreadBases](SpreadBases.lean) proves the overlap estimates,
[FlexibleFrame](FlexibleFrame.lean) constructs the nonexpanding readout and
[Scaling](Scaling.lean) proves the finite criterion and sharp coefficient.
