# At minimum cost the answer vectors form a cube

The [minimum full cost](FULL_CURVATURE.md) fixes the shape of every optimum.
Take n ≥ 1 questions, all N = 2ⁿ answer words and a positive margin γ.
Let r = √N. At the minimum squared Hessian norm F = 2γnr,

- the question coefficients uᵢ are mutually orthogonal with ‖uᵢ‖² = γr,
- the mixed coefficients are all zero,
- each context coefficient is vₓ = (Σᵢ sᵢₓ uᵢ)/r, with signs sᵢₓ = ±1.

Thus for any two contexts,

    ‖vₓ − vᵧ‖² = (4γ/r) × number of answers on which x and y differ.

A change of one answer moves the same distance from every starting word.
Changing k answers moves √k times that distance. This describes the normal
coefficient vectors at one point of the quadratic graph. The context axes
themselves are separate tangent coordinates. The result does not identify
those axes with points of a physical cube.

The model specifies binary answers and requires every word. It does not
specify the distances among their representations. Those distances are
forced by the objective and the curvature margins.

## Why equality is rigid

Write Aₓ = Σᵢ sᵢₓ uᵢ and Hₓ = Σᵢ ‖hᵢₓ‖². The signed margin conditions imply
Sₓ = ⟨Aₓ,vₓ⟩ + Hₓ − nγ ≥ 0. Expanding squares and cancelling the cross
terms by summing over all words yields

    r²(F − 2γnr) = Σₓ [‖Aₓ − r vₓ‖² + 2r Sₓ + 2r(r−1) Hₓ].

Every term is nonnegative. At equality the mixed norms vanish, every sign
constraint is tight and Aₓ = r vₓ. Multiply ⟨Aₓ,uⱼ⟩ = rγ sⱼₓ by sᵢₓ and
sum over x. Orthogonality of the sign columns gives the question Gram
matrix γr I. The formula for distances follows by subtracting signed sums.

## What survives near the minimum

The same identity bounds the total squared reconstruction error

    Σₓ ‖vₓ − Aₓ/r‖² ≤ F − 2γnr.

This estimate uses the actual question vectors. They can be nonorthogonal
away from the optimum. The bound alone does not imply that a near-optimum
is equally close to a regular cube. The coefficient one is sharp. Rescale
all optimal uᵢ by a positive factor other than one and divide all vₓ by that
factor. The margins remain tight, Hₓ stays zero and all excess cost appears
in the reconstruction error.

[Lean](RigidGeometry.lean) checks the identity, equality conditions,
orthogonality, distance formula and error bound for the algebraic Gauss
model. The rescaling example and graph interpretation are on paper.
Run `sh atlas/check-rigid-geometry.sh` and
`sh atlas/check-tests.sh -p 'test_rigid_geometry.py'`.
