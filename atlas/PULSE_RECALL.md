# When a velocity record stops being enough

The nine-fourths authoring tree (`papers`, revision `6a8562f3e`,
`ontology/formal-mathlib/Unification/WaveMemory.lean`) gives two distinct
symmetric acceleration profiles with identical final velocity. By symmetry
their first moments also agree, so they leave identical positions. A probe
acting only on that endpoint pair cannot separate those two histories.

[PulseRecall.lean](PulseRecall.lean) instead varies the first moment. On
the unit interval take a shape parameter |c| ≤ 3 and set

    x(t) = 1 + t³ − t⁴/2 + c(t³/3 − t⁴/2 + t⁵/5)
    a(t) = 2t(1−t)(3 + c(1−2t))
    k(t) = a(t)/x(t).

Lean checks the derivatives, positivity of x, nonnegativity of the profile
k, the equation x″ = kx, and the endpoints. The profile vanishes at both
ends, allowing continuous extension by zero. From common initial data
(1,0), every trajectory ends at (3/2 + c/30, 1).

After a common free drift d, apply the reversible shear (x,v) ↦ (x,v+gx).
The velocity difference for shapes c and b is exactly g(c−b)/30 for any
d. For example, c = ±3 and g = 1 give a gap of 0.2. With known drift
and nonzero gain, the final velocity identifies c in exact arithmetic.

The theorem `descends` says precisely when the kick induces a function on
the velocity record alone. It does so iff g = 0. In categorical language,
the projection identifying equal velocities respects free drift but fails
to respect composition with a nonzero kick. Which histories count as
equivalent depends on the operations a later observer can perform.

This is a standalone interval model with an idealised probe. The file does
not import the spacetime construction or prove realisability of an
instantaneous kick by a smooth wave. The memory occupies one positional
degree of freedom. It establishes neither universal programmability nor a
need for high dimension. Run `sh atlas/check-pulse-recall.sh` to check
the proofs and audit their axioms.
