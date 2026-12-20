# What does a coarse record leave to the interactions?

Take all binary answer strings of length n. Merge just two, leaving every other
string in its own class. The resulting record has exactly the same number of
labels whichever pair we merge. Yet merging opposite strings costs n times
as much in squared mixed coefficients as merging neighbours, provided the
direct scores span less than the required gap within each class.

## The exact result

In the quadratic graph model the signed sectional curvature for question i
and context x at the origin is

    K(i,x) = P(i,x) − ‖h(i,x)‖²,     P(i,x) = u(i) · v(x).

Require K ≥ γ for yes and K ≤ −γ for no, with γ positive. Fix any partition
of the strings. In each class, for each question, constrain the range of P
to be at most δ. This is a deterministic score constraint. It allows different
underlying vectors within a label, and says nothing about measurement noise.

Count one unit of D for each no entry whose class contains a yes on the same
question. Count the entry only once, regardless of how many yes witnesses
there are. For 0 ≤ δ ≤ 2γ the minimum over unrestricted normal dimensions is

    H = Σᵢ,ₓ ‖h(i,x)‖² = (2γ − δ) D.

A yes forces P ≥ γ. The nearby no therefore has P ≥ γ − δ and needs a
subtraction of at least 2γ − δ. These obligations add across entries.
They can all be met simultaneously in n normal dimensions. Set P to γ on
yes, −γ on unanimous no, and γ − δ on the remaining no entries. Use the
question axes to read out these scores and subtract exactly the required
amount on each remaining no. At δ = 2γ this needs no mixed term, so the
same construction works for every larger allowance.

With C available labels, D ≥ 2ⁿ − C. In a merged pair D equals the Hamming
distance, since each disagreement contributes one no. For larger groups
pairwise distances can overcount. In the class containing exactly
000, 001 and 011, the last position has one no and two yes witnesses.
Those two pairwise disagreements require only one correction there.

## Scope and verification

For r = √(2ⁿ), the construction has full squared Hessian cost
2γnr + (2γ − δ)(2 − δ/(γr))D. Optimality here concerns H alone.
Neither cost is a thermodynamic energy. The record labels alone do not
recover the answers. The interaction coefficients still depend on x.

[Lean](FiniteResolution.lean) proves the lower bound, capacity consequence,
score diameter, square identity and joint attainment. Run
`sh atlas/check-finite-resolution.sh` from the repository root.
[Exact rational tests](test_finite_resolution.py) cover all 15 partitions
for n = 2 and seven partitions for n = 4 at seven resolutions each.
