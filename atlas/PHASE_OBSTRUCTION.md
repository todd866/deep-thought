# A complete record with no continuous choice of representative

Take two complex amplitudes a and b with |a|²+|b|²=1. Their common phase is invisible to the [mixture measurements](COMPLEX_MIX.md). Retain

    H(a,b) = ( |a|²−|b|², 2 conjugate(a) b ).

The real coordinate t and complex coordinate z satisfy t²+|z|²=1. Every point on this sphere occurs. Two states give the same point exactly when one is the other multiplied by a common unit complex number. The map is the classical Hopf fibration in coordinates. See [MIT algebraic topology notes](https://ocw.mit.edu/courses/18-906-algebraic-topology-ii-spring-2020/e8a061a73ca1a451df8809c7a7fbc846_MIT18_906S20_notes.pdf#page=15). The contribution here is a Lean formalisation and its application to the detector model.

## A quantitative obstruction

For **every continuous decoder** D from the record sphere to normalised pairs, there exists a record p such that

    H(D(p)) = −p.

That is the largest possible displacement on the unit sphere. The reconstructed pair is orthogonal to the input in the complex inner product. Even allowing an arbitrary common phase adjustment, squared Euclidean error is 2. If normalisation is dropped, some input still has squared error equal to 1 plus the output energy. Always returning zero attains worst-case error 1 in that relaxed problem.

The proof takes the complex inner product of the input with its reconstruction. If this were everywhere nonzero, normalising it would give a continuous phase that flips sign under input negation. Restrict to the circle (a,0) with |a|=1. It contracts inside the allowed states through (√s a, √(1−s)). Lifting the phase along this contraction gives a continuous real angle on that circle. The intermediate value theorem forces equal angles at some antipodal inputs, contradicting the sign flip.

## What a detector can do

For t ≥ 0 choose a = √((1+t)/2) and b = z/(2a). For t < 0 choose b = √((1−t)/2) and a = conjugate(z)/(2b). Each local rule is well conditioned on its own half. Across t = 0 at z = −1 the rules approach opposite signed vectors representing the same physical record.

The [adaptive reference](COMPLEX_MIX.md) can change its choice discontinuously. Its error bound compares states up to common phase, so a reference switch is allowed. Keeping the spherical record itself is continuous and complete for relative information. A continuous trajectory may also use history to choose a phase along the path. The theorem addresses one memoryless decoder on the whole sphere. It does not require a physical discontinuity or a universal clock.

[Lean source](PhaseObstruction.lean) · [Coordinate tests](test_phase_obstruction.py). Run `sh atlas/check-phase-obstruction.sh` and `python3 -B -m unittest atlas.test_phase_obstruction atlas.test_complex_mix`.
